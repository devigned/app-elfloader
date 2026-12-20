/* SPDX-License-Identifier: BSD-3-Clause */
/*
 * Copyright (c) 2017, Stefan Lankes, RWTH Aachen University
 * All rights reserved.
 * Copyright (c) 2018, Pierre Olivier, Virginia Polytechnic Institute and
 * State University. All rights reserved.
 * Copyright (c) 2019, Simon Kuenzer <simon.kuenzer@neclab.eu>,
 * NEC Laboratories Europe GmbH, NEC Corporation. All rights reserved.
 * Copyright (c) 2023, Simon Kuenzer <simon@unikraft.io>,
 * Unikraft GmbH. All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *    * Redistributions of source code must retain the above copyright
 *      notice, this list of conditions and the following disclaimer.
 *    * Redistributions in binary form must reproduce the above copyright
 *      notice, this list of conditions and the following disclaimer in the
 *      documentation and/or other materials provided with the distribution.
 *    * Neither the name of the University nor the names of its contributors
 *      may be used to endorse or promote products derived from this
 *      software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
 * ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
 * WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
 * DISCLAIMED. IN NO EVENT SHALL THE REGENTS OR CONTRIBUTORS BE LIABLE FOR ANY
 * DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
 * (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
 * LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
 * ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
 * SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */
/*
 * Some code in this file was derived and adopted from:
 * HermiTux Kernel
 * https://github.com/ssrg-vt/hermitux-kernel, commit 2a3264d
 * File: tools/uhyve-elf.c
 * The authors of the original implementation are attributed in the license
 * header of this file. HermiTux kernel was released under BSD 3-clause
 * (see file /LICENSE in the HermiTux Kernel repository).
 */

#include <uk/config.h>

#include <libelf.h>
#include <gelf.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#if CONFIG_HAVE_VFS
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#endif /* CONFIG_HAVE_VFS */
#include <uk/assert.h>
#include <uk/print.h>
#include <uk/essentials.h>
#include <uk/arch/limits.h>
#include <uk/errptr.h>
#if CONFIG_LIBUKVMEM
#include <uk/vmem.h>
#include <uk/arch/limits.h>
#endif /* CONFIG_LIBUKVMEM */
#include <sys/mman.h>
#include <uk/paging.h>

#include "libelf_helper.h"
#include "elf_prog.h"

#ifndef MAP_ALIGNMENT_SHIFT
#define MAP_ALIGNMENT_SHIFT 21
#define MAP_ALIGNMENT_MASK  (0x1fU << MAP_ALIGNMENT_SHIFT)
#define MAP_ALIGNED(n)      (((unsigned int)(n) & 0x1fU) << MAP_ALIGNMENT_SHIFT)
#endif /* !MAP_ALIGNMENT_SHIFT */

#ifndef PN_XNUM
#define PN_XNUM 0xffff
#endif

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

#define ELF_VFS_HDR_BUFSZ	4096U
#define ELF_VFS_MAX_PHSZ	(1UL << 20)
#define ELF_LARGE_PAGE_SHIFT	21U
#define ELF_LARGE_PAGE_SIZE	(1UL << ELF_LARGE_PAGE_SHIFT)

static int get_phdr_mmap_prot(GElf_Phdr *phdr)
{
	int mmap_prot = 0;

	if (phdr->p_flags & PF_R)
		mmap_prot |= PROT_READ;
	if (phdr->p_flags & PF_W)
		mmap_prot |= PROT_WRITE;
	if (phdr->p_flags & PF_X)
		mmap_prot |= PROT_EXEC;

	return mmap_prot;
}

/*
 * Checks that ELF headers are valid and supported and
 * computes the size of needed virtual memory space for the image
 */
static int elf_load_parse(struct elf_prog *elf_prog, Elf *elf)
{
	GElf_Ehdr ehdr;
	GElf_Phdr phdr;
	size_t phi;
	int ret;

	UK_ASSERT(elf_prog);
	UK_ASSERT(elf);

	if (unlikely(elf_kind(elf) != ELF_K_ELF)) {
		uk_pr_err("%s: Image format not recognized or not supported\n",
			  elf_prog->name);
		ret = -ENOEXEC;
		goto err_out;
	}

	/*
	 * Executable Header
	 */
	if (unlikely(gelf_getehdr(elf, &ehdr) == NULL)) {
		elferr_err("%s: Failed to get executable header",
			   elf_prog->name);
		ret = -ENOEXEC;
		goto err_out;
	}
	/* Check machine */
	uk_pr_debug("%s: ELF machine type: %"PRIu16"\n",
		    elf_prog->name, ehdr.e_machine);
	if
#if CONFIG_ARCH_X86_64
	unlikely((ehdr.e_machine != EM_X86_64))
#elif CONFIG_ARCH_ARM_64
	unlikely((ehdr.e_machine != EM_AARCH64))
#else
#error "Unsupported machine type"
#endif
	{
		uk_pr_err("%s: ELF machine type mismatch!\n", elf_prog->name);
		ret = -ENOEXEC;
		goto err_out;
	}
	/* Check ABI */
	uk_pr_debug("%s: ELF OS ABI: %"PRIu8"\n",
		    elf_prog->name, ehdr.e_ident[EI_OSABI]);
	if (unlikely(ehdr.e_ident[EI_OSABI] != ELFOSABI_LINUX &&
	    ehdr.e_ident[EI_OSABI] != ELFOSABI_NONE)) {
		uk_pr_err("%s: ELF OS ABI unsupported: Require ELFOSABI_LINUX\n",
			  elf_prog->name);
		ret = -ENOEXEC;
		goto err_out;
	}
	/* Executable type
	 * NOTE: We support only position-independent binaries for now:
	 * https://www.openwall.com/lists/musl/2015/06/01/12
	 * These binaries are type ET_DYN
	 */
	uk_pr_debug("%s: ELF object type: %"PRIu16"\n",
		    elf_prog->name, ehdr.e_type);
	if (unlikely(ehdr.e_type != ET_DYN)) {
		uk_pr_err("%s: ELF executable is not position-independent!\n",
			  elf_prog->name);
		ret = -ENOEXEC;
		goto err_out;
	}

	/*
	 * Scan program headers
	 *
	 * While checking for compatible headers, we are also figuring out
	 * how much virtual memory needs to be reserved for loading the program.
	 */
	for (phi = 0; phi < ehdr.e_phnum; ++phi) {
		if (gelf_getphdr(elf, phi, &phdr) != &phdr) {
			elferr_warn("%s: Failed to get program header %"PRIu64"\n",
				    elf_prog->name, (uint64_t) phi);
			continue;
		}

		if (phdr.p_type == PT_INTERP) {
			if (elf_prog->interp.required) {
				uk_pr_err("%s: ELF executable requests multiple program interpreters: Unsupported\n",
					  elf_prog->name);
				ret = -ENOTSUP;
				goto err_out;
			}
			elf_prog->interp.required = true;
			continue;
		}

		if (phdr.p_type != PT_LOAD) {
			/* We do not need to look further into headers
			 * that are not marked as 'load'
			 */
			continue;
		}

		if (elf_prog->align < phdr.p_align)
			elf_prog->align = phdr.p_align;

		uk_pr_debug("%s: phdr[%"PRIu64"]: %c%c%c, offset: %p, vaddr: %p, paddr: %p, filesz: %"PRIu64" B, memsz %"PRIu64" B, align: %"PRIu64" B\n",
			    elf_prog->name, phi,
			    phdr.p_flags & PF_R ? 'R' : '-',
			    phdr.p_flags & PF_W ? 'W' : '-',
			    phdr.p_flags & PF_X ? 'X' : '-',
			    (void *) phdr.p_offset,
			    (void *) phdr.p_vaddr,
			    (void *) phdr.p_paddr,
			    (uint64_t) phdr.p_filesz,
			    (uint64_t) phdr.p_memsz,
			    (uint64_t) phdr.p_align);
		uk_pr_debug("%s: \\_ segment at pie + 0x%"PRIx64" (len: 0x%"PRIx64") from file @ 0x%"PRIx64" (len: 0x%"PRIx64")\n",
			    elf_prog->name, phdr.p_vaddr, phdr.p_memsz,
			    (uint64_t) phdr.p_offset, (uint64_t) phdr.p_filesz);

		if (elf_prog->lowerl == 0 && elf_prog->upperl == 0) {
			/* first run */
			elf_prog->lowerl = phdr.p_vaddr;
			elf_prog->upperl = elf_prog->lowerl + phdr.p_memsz;
		} else {
			/* Move lower and upper border */
			if (phdr.p_vaddr < elf_prog->lowerl)
				elf_prog->lowerl = phdr.p_vaddr;
			if (phdr.p_vaddr + phdr.p_memsz > elf_prog->upperl)
				elf_prog->upperl = phdr.p_vaddr + phdr.p_memsz;
		}
		UK_ASSERT(elf_prog->lowerl <= elf_prog->upperl);

		/* Calculate the in-memory phdr offset */
		if (phdr.p_offset <= ehdr.e_phoff &&
		    ehdr.e_phoff < phdr.p_offset + phdr.p_filesz)
			elf_prog->phdr.off = ehdr.e_phoff - phdr.p_offset +
					     phdr.p_vaddr;
	}
	uk_pr_debug("%s: base: pie + 0x%"PRIx64", len: 0x%"PRIx64"\n",
		    elf_prog->name, elf_prog->lowerl, elf_prog->upperl - elf_prog->lowerl);

	/* This should've been set a few lines above. It can't be 0 either
	 * because it would overlap with the actual Elf Header.
	 */
	if (unlikely(!elf_prog->phdr.off))
		return -ENOEXEC;

	elf_prog->phdr.num = ehdr.e_phnum;
	elf_prog->phdr.entsize = ehdr.e_phentsize;
	elf_prog->valen = UK_PAGING_PAGE_ALIGN_UP(elf_prog->upperl);
	return 0;

err_out:
	return ret;
}

#if CONFIG_LIBPOSIX_MMAP
static inline int elf_mmap_err(void)
{
	return (errno > 0) ? -errno : -ENOMEM;
}

static void elf_unload_vaimg(struct elf_prog *elf_prog)
{
	int rc;

	if (elf_prog->vabase) {
		if (elf_prog->va_mmap) {
			rc = munmap(elf_prog->vabase, elf_prog->valen);
			if (unlikely(rc))
				uk_pr_err("Failed to munmap %s: %d\n",
					  elf_prog->name, elf_mmap_err());
			elf_prog->va_mmap = false;
		} else {
			uk_free(elf_prog->a, elf_prog->vabase);
		}

		elf_prog->vabase = NULL;
		elf_prog->start = 0;
		elf_prog->entry = 0;
	}
}
#else /* !CONFIG_LIBPOSIX_MMAP */
static void elf_unload_vaimg(struct elf_prog *elf_prog)
{
	if (elf_prog->vabase) {
		uk_free(elf_prog->a, elf_prog->vabase);
		elf_prog->vabase = NULL;
		elf_prog->start = 0;
		elf_prog->entry = 0;
	}
}
#endif /* !CONFIG_LIBPOSIX_MMAP */

static int elf_load_imgcpy(struct elf_prog *elf_prog, Elf *elf,
			   const void *img_base, size_t img_len __unused)
{
	size_t phnum, phi;
	uintptr_t vastart;
	uintptr_t vaend;
	GElf_Ehdr ehdr;
	GElf_Phdr phdr;
	int ret;

	UK_ASSERT(elf_prog->align && UK_PAGING_PAGE_ALIGNED(elf_prog->align));

	if (unlikely(gelf_getehdr(elf, &ehdr) == NULL)) {
		elferr_err("%s: Failed to get executable header",
			   elf_prog->name);
		ret = -ENOEXEC;
		goto err_out;
	}

	elf_prog->vabase = uk_memalign(elf_prog->a, elf_prog->align,
				       elf_prog->valen);
	if (unlikely(!elf_prog->vabase)) {
		uk_pr_debug("%s: Not enough memory to load image (failed to allocate %"PRIu64" bytes)\n",
			    elf_prog->name, (uint64_t) elf_prog->valen);
		return -ENOMEM;
	}

	uk_pr_debug("%s: Program/Library memory region: 0x%"PRIx64"-0x%"PRIx64"\n",
		    elf_prog->name,
		    (uint64_t) elf_prog->vabase,
		    (uint64_t) elf_prog->vabase + elf_prog->valen);

	/* Load segments to allocated memory and set start & entry */
	if (unlikely(elf_getphnum(elf, &phnum) == 0)) {
		elferr_err("%s: Failed to get number of program headers",
			   elf_prog->name);
		ret = -ENOEXEC;
		goto err_free_img;
	}

	elf_prog->entry = (uintptr_t) elf_prog->vabase + ehdr.e_entry;
	for (phi = 0; phi < phnum; ++phi) {
		if (gelf_getphdr(elf, phi, &phdr) != &phdr) {
			elferr_warn("%s: Failed to get program header %"PRIu64"\n",
				    elf_prog->name, (uint64_t) phi);
			continue;
		}
		if (phdr.p_type != PT_LOAD)
			continue;

		vastart = phdr.p_vaddr + (uintptr_t)elf_prog->vabase;
		vaend   = vastart + phdr.p_filesz;
		if (!elf_prog->start || (vastart < elf_prog->start))
			elf_prog->start = vastart;

		uk_pr_debug("%s: Copying 0x%"PRIx64" - 0x%"PRIx64" -> 0x%"PRIx64" - 0x%"PRIx64"\n",
			    elf_prog->name,
			    (uint64_t) img_base + phdr.p_offset,
			    (uint64_t) img_base + phdr.p_offset + phdr.p_filesz,
			    (uint64_t) vastart,
			    (uint64_t) vaend);
		memcpy((void *) vastart,
		       (const void *)((uintptr_t) img_base + phdr.p_offset),
		       (size_t) phdr.p_filesz);

		/* Compute the area that needs to be zeroed */
		vastart = vaend;
		vaend   = vastart + (phdr.p_memsz - phdr.p_filesz);
		vaend   = UK_PAGING_PAGE_ALIGN_UP(vaend);
		uk_pr_debug("%s: Zeroing 0x%"PRIx64" - 0x%"PRIx64"\n",
			    elf_prog->name,
			    (uint64_t) (vastart),
			    (uint64_t) (vaend));
		memset((void *)(vastart), 0, vaend - vastart);
	}
	return 0;

err_free_img:
	elf_unload_vaimg(elf_prog);
err_out:
	return ret;
}

#if CONFIG_HAVE_VFS
#if CONFIG_LIBPOSIX_MMAP
/* If vastart + phdr.p_filesz (vastart) < vastart + phdr.p_memsz (vaend),
 * 0 out that remainder, either through memset or through anonymous mappings
 */
static int elf_load_mmap_filesz_memsz_diff(struct elf_prog *elf_prog,
					   GElf_Phdr *phdr __maybe_unused,
					   uintptr_t vastart, uintptr_t vaend)
{
	UK_ASSERT(elf_prog && phdr && vastart && vaend);

	/* Only zero if we have write permissions! */
	if (phdr->p_flags & PF_W) {
		uk_pr_debug("%s: Zeroing 0x%"PRIx64" - 0x%"PRIx64"\n",
			    elf_prog->name,
			    (uint64_t)(vastart),
			    (uint64_t)(vaend));

		/* From the last byte contained in filesz to the last
		 * byte contained in memsz, we can either have:
		 * 1. a page alignment adjustment, where the end
		 * address is just UK_PAGING_PAGE_ALIGN_UP(paddr + filesz),
		 * which means that our initial call to mmap already read in
		 * a page for us whose remaining bytes we memset without
		 * generating a page fault, because
		 * vaend - vastart < UK_PAGING_PAGE_SIZE
		 * ...
		 */
		memset((void *)vastart, 0,
		       UK_PAGING_PAGE_ALIGN_UP(vastart) - vastart);
	}

	if (vaend == UK_PAGING_PAGE_ALIGN_UP(vastart))
		return 0;

	/*
	 * ...
	 * 2. vaend - vastart >= UK_PAGING_PAGE_SIZE, which can happen if
	 * this segment contains a NOBITS section, such as .bss.
	 * If that is the case, then simply anonymously map this
	 * remaining area so that we don't waste time memsetting
	 * it (.bss is quite large).
	 */
	vastart = UK_PAGING_PAGE_ALIGN_UP(vastart);
	vastart = (uintptr_t)mmap((void *)vastart, vaend - vastart,
				  get_phdr_mmap_prot(phdr),
				  MAP_PRIVATE | MAP_FIXED | MAP_ANONYMOUS,
				  -1, 0);
	if (unlikely(vastart == (uintptr_t)MAP_FAILED)) {
		int rc = elf_mmap_err();

		uk_pr_err("Failed to mmap the NOBITS part of phdr at "
			  "offset %lu: %d\n", phdr->p_offset, rc);
		return rc;
	}

	return 0;
}

/* Use this to mmap first PT_LOAD */
static int do_elf_load_fdphdr_0(struct elf_prog *elf_prog,
				GElf_Phdr *phdr, int fd)
{
	uintptr_t raw, aligned, vastart, vaend;
	uint64_t delta_p_offset;
	__sz valen, align, span, lead, trail;
	int rc;

	/* First start/vabase can't be !0 before loading first PT_LOAD */
	UK_ASSERT(!elf_prog->start && !elf_prog->vabase && phdr);

	delta_p_offset = phdr->p_vaddr -
			 UK_PAGING_PAGE_ALIGN_DOWN(phdr->p_vaddr);
	if (unlikely(phdr->p_offset < delta_p_offset))
		return -ENOEXEC;

	valen = UK_PAGING_PAGE_ALIGN_UP(elf_prog->valen);
	align = MAX(elf_prog->align, (__sz)UK_PAGING_PAGE_SIZE);
	align = UK_PAGING_PAGE_ALIGN_UP(align);
	if (valen >= ELF_LARGE_PAGE_SIZE && align < ELF_LARGE_PAGE_SIZE)
		align = ELF_LARGE_PAGE_SIZE;
	if (unlikely(!valen || valen > __SZ_MAX - align))
		return -ENOMEM;

	/* Prefer a single aligned reservation so [aligned, aligned + valen)
	 * is established in one VAS lock acquisition without trim splits,
	 * falling back to over-map + munmap when MAP_ALIGNED is unsupported.
	 */
	if (align == UK_PAGING_PAGE_SIZE) {
		raw = (uintptr_t)mmap(NULL, valen, PROT_NONE,
				      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
		if (unlikely(raw == (uintptr_t)MAP_FAILED)) {
			rc = elf_mmap_err();
			uk_pr_err("Failed to reserve PIE area: %d\n", rc);
			return rc;
		}
		aligned = raw;
		goto have_reservation;
	}
	if ((align & (align - 1)) == 0) {
		unsigned int shift = (unsigned int)__builtin_ctzl(align);

		if (shift <= 31U) {
			raw = (uintptr_t)mmap(NULL, valen, PROT_NONE,
					      MAP_PRIVATE | MAP_ANONYMOUS |
					      MAP_ALIGNED(shift), -1, 0);
			if (raw != (uintptr_t)MAP_FAILED) {
				if ((raw & (align - 1)) == 0) {
					aligned = raw;
					goto have_reservation;
				}
				(void)munmap((void *)raw, valen);
			} else if (errno != EINVAL) {
				rc = elf_mmap_err();
				uk_pr_err("Failed to reserve PIE area: %d\n",
					  rc);
				return rc;
			}
		}
	}

	span = valen + align;
	raw = (uintptr_t)mmap(NULL, span, PROT_NONE,
			      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	if (unlikely(raw == (uintptr_t)MAP_FAILED)) {
		rc = elf_mmap_err();
		uk_pr_err("Failed to reserve PIE area: %d\n", rc);
		return rc;
	}

	aligned = ALIGN_UP(raw, align);
	lead = aligned - raw;
	if (lead > 0 && unlikely(munmap((void *)raw, lead) != 0)) {
		rc = elf_mmap_err();
		(void)munmap((void *)raw, span);
		uk_pr_err("Failed to trim PIE leading pad: %d\n", rc);
		return rc;
	}
	trail = (raw + span) - (aligned + valen);
	if (trail > 0 && unlikely(munmap((void *)(aligned + valen), trail) != 0)) {
		rc = elf_mmap_err();
		(void)munmap((void *)aligned, span - lead);
		uk_pr_err("Failed to trim PIE trailing pad: %d\n", rc);
		return rc;
	}

have_reservation:
	elf_prog->vabase = (void *)aligned;
	elf_prog->valen = valen;
	elf_prog->va_mmap = true;
	/* We got ehdr.e_entry added initially at the start of load */
	elf_prog->entry += aligned;

	uk_pr_debug("%s: Program/Library memory region: 0x%"PRIx64"-0x%"PRIx64"\n",
		    elf_prog->name,
		    (uint64_t)elf_prog->vabase,
		    (uint64_t)elf_prog->vabase + elf_prog->valen);

	if (phdr->p_filesz) {
		void *seg_addr = (void *)UK_PAGING_PAGE_ALIGN_DOWN(
			aligned + phdr->p_vaddr);

		vastart = (uintptr_t)mmap(seg_addr,
					  phdr->p_filesz + delta_p_offset,
					  get_phdr_mmap_prot(phdr),
					  MAP_PRIVATE | MAP_FIXED,
					  fd,
					  phdr->p_offset - delta_p_offset);
		if (unlikely(vastart == (uintptr_t)MAP_FAILED)) {
			rc = elf_mmap_err();
			uk_pr_err("Failed to mmap first phdr: %d\n", rc);
			return rc;
		}
		elf_prog->start = vastart;
		vastart += phdr->p_filesz + delta_p_offset;
		vaend = UK_PAGING_PAGE_ALIGN_UP(vastart + (phdr->p_memsz -
							   phdr->p_filesz));
	} else {
		vastart = UK_PAGING_PAGE_ALIGN_DOWN(aligned + phdr->p_vaddr);
		elf_prog->start = vastart;
		vaend = UK_PAGING_PAGE_ALIGN_UP(vastart + phdr->p_memsz +
						delta_p_offset);
	}

	uk_pr_debug("%s: Memory mapped 0x%"PRIx64" - 0x%"PRIx64"\n",
		    elf_prog->name,
		    (uint64_t)elf_prog->start,
		    (uint64_t)vastart);

	/* mmap anonymously what we are left if memsz > filesz */
	if (vaend > vastart) {
		rc = elf_load_mmap_filesz_memsz_diff(elf_prog, phdr,
						     vastart, vaend);
		if (unlikely(rc)) {
			uk_pr_err("Failed to map difference between filesz and "
				  "memsz\n");
			return rc;
		}
	}

	return 0;
}

/* Use this to mmap every PT_LOAD but the first one */
static int do_elf_load_fdphdr_not0(struct elf_prog *elf_prog,
				   GElf_Phdr *phdr, int fd)
{
	uintptr_t vastart, vaend;
	uint64_t delta_p_offset;
	void *addr;
	int rc;

	/* If this is not the first PT_LOAD then vabase/start must be != 0 */
	UK_ASSERT(elf_prog->vabase && elf_prog->start && phdr);

	/* PT_LOAD's paddr may be misaligned, so keep in mind the
	 * offset from what should have been the aligned paddr to
	 * what we ended up with.
	 * As per ELF spec, the file offset and virtual/physical address
	 * are congruent modulo alignment, which must be multiple of page size.
	 * Therefore, taking care of the address misalignment will also take
	 * care of the file misalignment.
	 */
	delta_p_offset = phdr->p_vaddr -
			 UK_PAGING_PAGE_ALIGN_DOWN(phdr->p_vaddr);

	addr = (void *)UK_PAGING_PAGE_ALIGN_DOWN((phdr->p_vaddr +
						 (uintptr_t)elf_prog->vabase));

	uk_pr_debug("%s: Memory mapping 0x%"PRIx64" - 0x%"PRIx64" to 0x%"PRIx64" - 0x%"PRIx64"\n",
		    elf_prog->name,
		    (uint64_t)phdr->p_offset - delta_p_offset,
		    (uint64_t)phdr->p_offset + phdr->p_filesz + delta_p_offset,
		    (uint64_t)addr,
		    (uint64_t)addr + (uint64_t)phdr->p_filesz + delta_p_offset);

	/* mmap with all flags. If protections are enabled, these will
	 * be manually re-adjusted later.
	 */
	if (phdr->p_filesz) {
		vastart = (uintptr_t)mmap(addr, phdr->p_filesz + delta_p_offset,
					  get_phdr_mmap_prot(phdr),
					  MAP_FIXED | MAP_PRIVATE,
					  fd, phdr->p_offset - delta_p_offset);
		if (unlikely(vastart == (uintptr_t)MAP_FAILED)) {
			rc = elf_mmap_err();
			uk_pr_err("Failed to mmap the phdr at offset %lu: %d\n",
				  phdr->p_offset, rc);
			return rc;
		}

		vastart += phdr->p_filesz + delta_p_offset;
		vaend = UK_PAGING_PAGE_ALIGN_UP(vastart +
				      (phdr->p_memsz - phdr->p_filesz));
	} else {
		vastart = (uintptr_t)addr;
		vaend = UK_PAGING_PAGE_ALIGN_UP(vastart + phdr->p_memsz +
				      delta_p_offset);
	}

	/* mmap anonymously what we are left if memsz > filesz */
	if (vaend > vastart) {
		rc = elf_load_mmap_filesz_memsz_diff(elf_prog, phdr,
						     vastart, vaend);
		if (unlikely(rc)) {
			uk_pr_err("Failed to map difference between filesz and "
				  "memsz\n");
			return rc;
		}
	}

	return 0;
}

static int elf_load_fdphdr(struct elf_prog *elf_prog, GElf_Phdr *phdr, int fd)
{
	if (elf_prog->vabase && elf_prog->start)
		return do_elf_load_fdphdr_not0(elf_prog, phdr, fd);

	return do_elf_load_fdphdr_0(elf_prog, phdr, fd);
}
#else /* !CONFIG_LIBPOSIX_MMAP */
/* Read from fd exact `len` bytes from offset `roff`, fail otherwise */
static int elf_load_fdphdr_read(int fd, off_t roff, void *dst, size_t len)
{
	ssize_t rc;
	char *ptr;

	ptr = (char *)dst;
	while (len) {
		rc = pread(fd, ptr, len, roff);
		if (unlikely(rc < 0)) {
			if (errno == EINTR)
				continue; /* retry */
			/* abort on any other error */
			return -errno;
		}
		if (unlikely(rc == 0))
			break; /* end-of-file */

		/* prepare for next piece to read */
		len -= rc;
		ptr += rc;
		roff += rc;
	}

	if (unlikely(len != 0))
		return -ENOEXEC; /* unexpected EOF */
	return 0;
}

static int elf_load_fdphdr(struct elf_prog *elf_prog, GElf_Phdr *phdr, int fd)
{
	uintptr_t vastart, vaend;
	int ret;

	vastart = phdr->p_vaddr + (uintptr_t)elf_prog->vabase;
	vaend   = vastart + phdr->p_filesz;
	if (!elf_prog->start || (vastart < elf_prog->start))
		elf_prog->start = vastart;

	uk_pr_debug("%s: Reading 0x%"PRIx64" - 0x%"PRIx64" to 0x%"PRIx64" - 0x%"PRIx64"\n",
		    elf_prog->name,
		    (uint64_t)phdr->p_offset,
		    (uint64_t)phdr->p_offset + phdr->p_filesz,
		    (uint64_t)vastart,
		    (uint64_t)vaend);

	ret = elf_load_fdphdr_read(fd, phdr->p_offset, (void *)vastart,
				   phdr->p_filesz);
	if (unlikely(ret < 0)) {
		uk_pr_err("%s: Read error: %s\n", elf_prog->name,
			  strerror(-ret));
		return ret;
	}

	/* Compute the area that needs to be zeroed */
	vastart = vaend;
	vaend = vastart + (phdr->p_memsz - phdr->p_filesz);
	vaend = UK_PAGING_PAGE_ALIGN_UP(vaend);
	uk_pr_debug("%s: Zeroing 0x%"PRIx64" - 0x%"PRIx64"\n",
		    elf_prog->name,
		    (uint64_t)(vastart),
		    (uint64_t)(vaend));
	memset((void *)(vastart), 0, vaend - vastart);

	return 0;
}
#endif /* !CONFIG_LIBPOSIX_MMAP */

static int elf_vfs_pread(int fd, void *dst, size_t len, off_t off, size_t *got)
{
	char *p = (char *)dst;
	size_t total = 0;

	while (total < len) {
		ssize_t rc = pread(fd, p + total, len - total,
				   off + (off_t)total);

		if (unlikely(rc < 0)) {
			if (errno == EINTR)
				continue;
			return (errno > 0) ? -errno : -EIO;
		}
		if (rc == 0)
			break;
		total += (size_t)rc;
	}
	*got = total;
	return 0;
}

static int elf_vfs_pread_exact(int fd, void *dst, size_t len, off_t off)
{
	size_t got = 0;
	int rc = elf_vfs_pread(fd, dst, len, off, &got);

	if (unlikely(rc < 0))
		return rc;
	if (unlikely(got != len))
		return -ENOEXEC;
	return 0;
}

static int elf_vfs_parse_and_load(struct elf_prog *elf_prog, int fd,
				  bool nointerp)
{
	uint8_t hdr_buf[ELF_VFS_HDR_BUFSZ];
	uint8_t *phdr_alloc = NULL;
	const uint8_t *phdr_bytes;
	Elf64_Ehdr ehdr;
	GElf_Phdr phdr, interp_phdr;
	size_t got = 0, phsz, phi, nload = 0;
	int ret;

	ret = elf_vfs_pread(fd, hdr_buf, sizeof(hdr_buf), 0, &got);
	if (unlikely(ret < 0))
		return ret;
	if (unlikely(got < sizeof(Elf64_Ehdr)))
		return -ENOEXEC;

	memcpy(&ehdr, hdr_buf, sizeof(ehdr));
	if (unlikely(ehdr.e_ident[EI_MAG0] != ELFMAG0 ||
		     ehdr.e_ident[EI_MAG1] != ELFMAG1 ||
		     ehdr.e_ident[EI_MAG2] != ELFMAG2 ||
		     ehdr.e_ident[EI_MAG3] != ELFMAG3 ||
		     ehdr.e_ident[EI_CLASS] != ELFCLASS64 ||
		     ehdr.e_ident[EI_DATA] != ELFDATA2LSB ||
		     ehdr.e_ident[EI_VERSION] != EV_CURRENT ||
		     ehdr.e_version != EV_CURRENT))
		return -ENOEXEC;

	if (unlikely(ehdr.e_ident[EI_OSABI] != ELFOSABI_LINUX &&
		     ehdr.e_ident[EI_OSABI] != ELFOSABI_NONE))
		return -ENOEXEC;

#if CONFIG_ARCH_X86_64
	if (unlikely(ehdr.e_machine != EM_X86_64))
		return -ENOEXEC;
#elif CONFIG_ARCH_ARM_64
	if (unlikely(ehdr.e_machine != EM_AARCH64))
		return -ENOEXEC;
#else
#error "Unsupported machine type"
#endif

	if (unlikely(ehdr.e_type != ET_DYN))
		return -ENOEXEC;
	if (unlikely(ehdr.e_ehsize < sizeof(Elf64_Ehdr) ||
		     ehdr.e_phentsize != sizeof(Elf64_Phdr) ||
		     ehdr.e_phnum == 0 || ehdr.e_phnum >= PN_XNUM))
		return -ENOEXEC;

	phsz = (size_t)ehdr.e_phnum * sizeof(Elf64_Phdr);
	if (unlikely(phsz == 0 || phsz > ELF_VFS_MAX_PHSZ))
		return -ENOEXEC;
	if (unlikely(ehdr.e_phoff > (uint64_t)__OFF_MAX ||
		     (uint64_t)__OFF_MAX - ehdr.e_phoff < phsz ||
		     ehdr.e_phoff > __SZ_MAX - phsz))
		return -ENOEXEC;

	if (ehdr.e_phoff + phsz <= got) {
		phdr_bytes = hdr_buf + (size_t)ehdr.e_phoff;
	} else {
		phdr_alloc = uk_malloc(elf_prog->a, phsz);
		if (unlikely(!phdr_alloc))
			return -ENOMEM;
		ret = elf_vfs_pread_exact(fd, phdr_alloc, phsz,
					  (off_t)ehdr.e_phoff);
		if (unlikely(ret < 0)) {
			uk_free(elf_prog->a, phdr_alloc);
			return ret;
		}
		phdr_bytes = phdr_alloc;
	}

	memset(&interp_phdr, 0, sizeof(interp_phdr));
	for (phi = 0; phi < ehdr.e_phnum; ++phi) {
		size_t eff_align;
		uintptr_t seg_end;

		memcpy(&phdr, phdr_bytes + phi * sizeof(Elf64_Phdr),
		       sizeof(phdr));

		if (phdr.p_type == PT_INTERP) {
			if (unlikely(elf_prog->interp.required || nointerp)) {
				ret = -ENOTSUP;
				goto out;
			}
			if (unlikely(phdr.p_filesz < 2 ||
				     phdr.p_filesz > PATH_MAX ||
				     phdr.p_offset > (uint64_t)__OFF_MAX ||
				     (uint64_t)__OFF_MAX - phdr.p_offset <
				     phdr.p_filesz)) {
				ret = -ENOEXEC;
				goto out;
			}
			elf_prog->interp.required = true;
			interp_phdr = phdr;
			continue;
		}

		if (phdr.p_type != PT_LOAD)
			continue;

		if (unlikely(phdr.p_filesz > phdr.p_memsz)) {
			ret = -ENOEXEC;
			goto out;
		}
		if (unlikely(phdr.p_memsz > ~(uintptr_t)0 ||
			     (uintptr_t)phdr.p_vaddr >
			     ~(uintptr_t)0 - (uintptr_t)phdr.p_memsz ||
			     phdr.p_filesz > __SZ_MAX - UK_PAGING_PAGE_SIZE ||
			     phdr.p_offset > (uint64_t)__OFF_MAX ||
			     (uint64_t)__OFF_MAX - phdr.p_offset <
			     phdr.p_filesz)) {
			ret = -ENOEXEC;
			goto out;
		}
		if (unlikely(phdr.p_align > 1 &&
			     (phdr.p_align & (phdr.p_align - 1)) != 0)) {
			ret = -ENOEXEC;
			goto out;
		}
		eff_align = MAX((size_t)phdr.p_align,
				(size_t)UK_PAGING_PAGE_SIZE);
		if (unlikely(((phdr.p_vaddr - phdr.p_offset) &
			      (eff_align - 1)) != 0)) {
			ret = -ENOEXEC;
			goto out;
		}
		if (unlikely(phdr.p_offset <
			     (phdr.p_vaddr & (UK_PAGING_PAGE_SIZE - 1)))) {
			ret = -ENOEXEC;
			goto out;
		}

		if (elf_prog->align < eff_align)
			elf_prog->align = eff_align;

		seg_end = (uintptr_t)phdr.p_vaddr + (uintptr_t)phdr.p_memsz;
		if (nload == 0) {
			elf_prog->lowerl = (uintptr_t)phdr.p_vaddr;
			elf_prog->upperl = seg_end;
		} else {
			if ((uintptr_t)phdr.p_vaddr < elf_prog->lowerl)
				elf_prog->lowerl = (uintptr_t)phdr.p_vaddr;
			if (seg_end > elf_prog->upperl)
				elf_prog->upperl = seg_end;
		}

		if (phdr.p_offset <= ehdr.e_phoff &&
		    ehdr.e_phoff < phdr.p_offset + phdr.p_filesz)
			elf_prog->phdr.off = (uintptr_t)(ehdr.e_phoff -
							 phdr.p_offset +
							 phdr.p_vaddr);
		nload++;
	}

	if (unlikely(nload == 0 || !elf_prog->phdr.off ||
		     elf_prog->upperl == 0 ||
		     elf_prog->upperl > __SZ_MAX - UK_PAGING_PAGE_SIZE)) {
		ret = -ENOEXEC;
		goto out;
	}

	elf_prog->phdr.num = ehdr.e_phnum;
	elf_prog->phdr.entsize = ehdr.e_phentsize;
	elf_prog->valen = UK_PAGING_PAGE_ALIGN_UP(elf_prog->upperl);

#if CONFIG_LIBPOSIX_MMAP
	elf_prog->entry = (uintptr_t)ehdr.e_entry;
#else /* !CONFIG_LIBPOSIX_MMAP */
	elf_prog->vabase = uk_memalign(elf_prog->a, elf_prog->align,
				       elf_prog->valen);
	if (unlikely(!elf_prog->vabase)) {
		ret = -ENOMEM;
		goto out;
	}
	elf_prog->entry = (uintptr_t)elf_prog->vabase + (uintptr_t)ehdr.e_entry;
#endif /* !CONFIG_LIBPOSIX_MMAP */

	if (elf_prog->interp.required) {
		elf_prog->interp.path = malloc((size_t)interp_phdr.p_filesz);
		if (unlikely(!elf_prog->interp.path)) {
			ret = -ENOMEM;
			goto err_unload;
		}
		if (interp_phdr.p_offset <= __SZ_MAX - interp_phdr.p_filesz &&
		    interp_phdr.p_offset + interp_phdr.p_filesz <= got) {
			memcpy(elf_prog->interp.path,
			       hdr_buf + (size_t)interp_phdr.p_offset,
			       (size_t)interp_phdr.p_filesz);
		} else {
			ret = elf_vfs_pread_exact(fd, elf_prog->interp.path,
						  (size_t)interp_phdr.p_filesz,
						  (off_t)interp_phdr.p_offset);
			if (unlikely(ret < 0))
				goto err_unload;
		}
		elf_prog->interp.path[interp_phdr.p_filesz - 1] = '\0';
		if (unlikely(elf_prog->interp.path[0] == '\0')) {
			ret = -ENOEXEC;
			goto err_unload;
		}
	}

	for (phi = 0; phi < ehdr.e_phnum; ++phi) {
		memcpy(&phdr, phdr_bytes + phi * sizeof(Elf64_Phdr),
		       sizeof(phdr));
		if (phdr.p_type != PT_LOAD)
			continue;
		ret = elf_load_fdphdr(elf_prog, &phdr, fd);
		if (unlikely(ret))
			goto err_unload;
	}

#if CONFIG_LIBUKVMEM && !CONFIG_LIBPOSIX_MMAP
	{
		struct uk_vas *vas = uk_vas_get_active();

		if (!PTRISERR(vas)) {
			for (phi = 0; phi < ehdr.e_phnum; ++phi) {
				uintptr_t vastart, vaend;

				memcpy(&phdr,
				       phdr_bytes + phi * sizeof(Elf64_Phdr),
				       sizeof(phdr));
				if (phdr.p_type != PT_LOAD)
					continue;
				vastart = UK_PAGING_PAGE_ALIGN_DOWN(
					(uintptr_t)phdr.p_vaddr +
					(uintptr_t)elf_prog->vabase);
				vaend = UK_PAGING_PAGE_ALIGN_UP(
					(uintptr_t)phdr.p_vaddr +
					(uintptr_t)elf_prog->vabase +
					(uintptr_t)phdr.p_memsz);
				(void)uk_vma_set_attr(
					vas, vastart, vaend - vastart,
					((phdr.p_flags & PF_R) ?
					  UK_PAGING_PAGE_ATTR_PROT_READ : 0) |
					((phdr.p_flags & PF_W) ?
					  UK_PAGING_PAGE_ATTR_PROT_WRITE : 0) |
					((phdr.p_flags & PF_X) ?
					  UK_PAGING_PAGE_ATTR_PROT_EXEC : 0),
					0);
			}
		}
	}
#endif /* CONFIG_LIBUKVMEM && !CONFIG_LIBPOSIX_MMAP */

	ret = 0;
	goto out;

err_unload:
	elf_unload_vaimg(elf_prog);
	free(elf_prog->interp.path);
	elf_prog->interp.path = NULL;
out:
	if (phdr_alloc)
		uk_free(elf_prog->a, phdr_alloc);
	return ret;
}
#endif /* CONFIG_HAVE_VFS */

#if CONFIG_LIBUKVMEM
static int elf_load_ptprotect(struct elf_prog *elf_prog, Elf *elf)
{
	uintptr_t vastart;
	uintptr_t vaend;
	uintptr_t valen;
	struct uk_vas *vas;
	GElf_Ehdr ehdr;
	GElf_Phdr phdr;
	size_t phnum, phi;
	int ret;

	vas = uk_vas_get_active();
	if (unlikely(PTRISERR(vas))) {
		uk_pr_warn("%s: Unable to set page protections bits. Continuing without. Program execution might be unsafe or fail.\n",
			   elf_prog->name);
		return 0;
	}

	if (unlikely(gelf_getehdr(elf, &ehdr) == NULL)) {
		elferr_err("%s: Failed to get executable header",
			   elf_prog->name);
		return -ENOEXEC;
	}

	if (unlikely(elf_getphnum(elf, &phnum) == 0)) {
		elferr_err("%s: Failed to get number of program headers",
			   elf_prog->name);
		return -ENOEXEC;
	}

	/*
	 * Setup memory protection
	 */
	for (phi = 0; phi < phnum; ++phi) {
		if (gelf_getphdr(elf, phi, &phdr) != &phdr) {
			elferr_warn("%s: Failed to get program header %"PRIu64"\n",
				    elf_prog->name, (uint64_t) phi);
			continue;
		}
		if (phdr.p_type != PT_LOAD)
			continue;

		vastart = phdr.p_vaddr + (uintptr_t)elf_prog->vabase;
		vaend   = vastart + phdr.p_memsz;
		vastart = UK_PAGING_PAGE_ALIGN_DOWN(vastart);
		vaend   = UK_PAGING_PAGE_ALIGN_UP(vaend);
		valen   = vaend - vastart;
		uk_pr_debug("%s: Protecting 0x%"PRIx64" - 0x%"PRIx64": %c%c%c\n",
				elf_prog->name,
				(uint64_t) vastart,
				(uint64_t) vaend,
				phdr.p_flags & PF_R ? 'R' : '-',
				phdr.p_flags & PF_W ? 'W' : '-',
				phdr.p_flags & PF_X ? 'X' : '-');
		ret = uk_vma_set_attr(vas, vastart, valen,
				((phdr.p_flags & PF_R) ?
				  UK_PAGING_PAGE_ATTR_PROT_READ  : 0x0) |
				((phdr.p_flags & PF_W) ?
				  UK_PAGING_PAGE_ATTR_PROT_WRITE : 0x0) |
				((phdr.p_flags & PF_X) ?
				  UK_PAGING_PAGE_ATTR_PROT_EXEC  : 0x0),
				0);
		if (ret < 0)
			uk_pr_err("%s: Failed to set protection bits: %d. Program execution may fail or might be unsafe.\n",
				  elf_prog->name, ret);
	}
	return 0;
}

static void elf_unload_ptunprotect(struct elf_prog *elf_prog)
{
	uintptr_t vastart;
	uintptr_t vaend;
	uintptr_t valen;
	struct uk_vas *vas;
	int ret;

	if (elf_prog->va_mmap || !elf_prog->vabase)
		return;

	vas = uk_vas_get_active();
	if (PTRISERR(vas)) {
		uk_pr_warn("%s: Unable to restore page protections bits.\n",
			   elf_prog->name);
		return;
	}

	vastart = (uintptr_t) elf_prog->vabase;
	vaend   = vastart + (uintptr_t) elf_prog->valen;
	vastart = UK_PAGING_PAGE_ALIGN_DOWN(vastart);
	vaend   = UK_PAGING_PAGE_ALIGN_UP(vaend);
	valen   = vaend - vastart;
	uk_pr_debug("%s: Restore RW- protection: 0x%"PRIx64" - 0x%"PRIx64"\n",
		    elf_prog->name, (uint64_t) vastart, (uint64_t) vaend);
	ret = uk_vma_set_attr(vas, vastart, valen,
			      (UK_PAGING_PAGE_ATTR_PROT_READ |
			       UK_PAGING_PAGE_ATTR_PROT_WRITE),
			      0);
	if (unlikely(ret < 0))
		uk_pr_err("%s: Failed to restore protection bits: %d.\n",
			  elf_prog->name, ret);
}
#else /* !CONFIG_LIBUKVMEM */
#define elf_load_ptprotect(p, e) ({ (void)(p); (void)(e); 0; })
#define elf_unload_ptunprotect(p) do { (void)(p); } while (0)
#endif /* !CONFIG_LIBUKVMEM */

void elf_prog_free(struct elf_prog *elf_prog)
{
	if (elf_prog->interp.prog && !PTRISERR(elf_prog->interp.prog))
		elf_prog_free(elf_prog->interp.prog);
	if (elf_prog->interp.path)
		free(elf_prog->interp.path);
	uk_free(elf_prog->a, elf_prog);
}

void elf_unload(struct elf_prog *elf_prog)
{
	if (elf_prog->interp.prog && !PTRISERR(elf_prog->interp.prog))
		elf_unload(elf_prog->interp.prog);
	if (elf_prog->interp.path)
		free(elf_prog->interp.path);
	elf_unload_ptunprotect(elf_prog);
	elf_unload_vaimg(elf_prog);
	uk_free(elf_prog->a, elf_prog);
}

struct elf_prog *elf_load_img(struct uk_alloc *a, void *img_base,
			      size_t img_len, const char *progname)
{
	struct elf_prog *elf_prog = NULL;
	Elf *elf;
	int ret;

	elf = elf_memory(img_base, img_len);
	if (unlikely(!elf)) {
		elferr_err("%s: Failed to initialize ELF parser\n",
			   progname);
		ret = -EBUSY;
		goto err_out;
	}

	elf_prog = uk_calloc(a, 1, sizeof(*elf_prog));
	if (unlikely(!elf_prog)) {
		ret = -ENOMEM;
		goto err_end_elf;
	}
	elf_prog->a = a;
	elf_prog->name = progname;

	ret = elf_load_parse(elf_prog, elf);
	if (unlikely(ret < 0)) {
		uk_pr_err("%s: Parsing of ELF image failed: %s (%d)\n",
			  progname, strerror(-ret), ret);
		goto err_free_elf_prog;
	}
	if (unlikely(elf_prog->interp.required)) {
		uk_pr_err("%s: Requests program interpreter: Unsupported for in-memory ELF images\n",
			  progname);
		ret = -ENOTSUP;
		goto err_free_elf_prog;
	}

	ret = elf_load_imgcpy(elf_prog, elf, img_base, img_len);
	if (unlikely(ret < 0)) {
		uk_pr_err("%s: Failed to copy the executable: %d\n",
			  progname, ret);
		goto err_free_elf_prog;
	}

	ret = elf_load_ptprotect(elf_prog, elf);
	if (unlikely(ret < 0)) {
		uk_pr_err("%s: Failed to set page protection bits: %d\n",
			  progname, ret);
		goto err_unload_vaimg;
	}

	elf_end(elf);
	return elf_prog;

err_unload_vaimg:
	elf_unload_vaimg(elf_prog);
err_free_elf_prog:
	uk_free(a, elf_prog);
err_end_elf:
	elf_end(elf);
err_out:
	return ERR2PTR(ret);
}

#if CONFIG_HAVE_VFS
static struct elf_prog *do_elf_load_vfs(struct uk_alloc *a, const char *path,
					const char *progname, bool nointerp)
{
	int fd = -1;
#if CONFIG_APPELFLOADER_VFSEXEC_EXECBIT
	struct stat fd_stat;
#endif /* CONFIG_APPELFLOADER_VFSEXEC_EXECBIT */
	struct elf_prog *elf_prog = NULL;
	int ret;

	fd = open(path, O_RDONLY);
	if (unlikely(fd < 0)) {
		uk_pr_err("%s: Failed to execute %s: %s\n",
			  progname, path, strerror(errno));
		ret = -errno;
		goto err_out;
	}

#if CONFIG_APPELFLOADER_VFSEXEC_EXECBIT
	/* Check for executable bit */
	ret = fstat(fd, &fd_stat);
	if (unlikely(ret != 0)) {
		uk_pr_err("%s: Failed to execute %s: %s\n",
			  progname, path, strerror(errno));
		ret = -errno;
		goto err_close_fd;
	}
	if (unlikely(!(fd_stat.st_mode & S_IXUSR))) {
		uk_pr_err("%s: Failed to execute %s: %s\n",
			  progname, path, strerror(EPERM));
		ret = -EPERM;
		goto err_close_fd;
	}
#else /* !CONFIG_APPELFLOADER_VFSEXEC_EXECBIT */
	uk_pr_debug("%s: Note, ignoring executable bit state\n", progname);
#endif /* !CONFIG_APPELFLOADER_VFSEXEC_EXECBIT */

	elf_prog = uk_calloc(a, 1, sizeof(*elf_prog));
	if (unlikely(!elf_prog)) {
		ret = -ENOMEM;
		goto err_close_fd;
	}
	elf_prog->a = a;
	elf_prog->name = progname;
	elf_prog->path = path;

	ret = elf_vfs_parse_and_load(elf_prog, fd, nointerp);
	if (unlikely(ret < 0)) {
		uk_pr_err("%s: Failed to load ELF %s: %d\n",
			  progname, path, ret);
		goto err_free_elf_prog;
	}

	close(fd);
	return elf_prog;

err_free_elf_prog:
	uk_free(a, elf_prog);
err_close_fd:
	close(fd);
err_out:
	return ERR2PTR(ret);
}

struct elf_prog *elf_load_vfs(struct uk_alloc *a, const char *path,
			      const char *progname)
{
	struct elf_prog *elf_prog;
	int err;

	elf_prog = do_elf_load_vfs(a, path, progname, false);
	if (PTRISERR(elf_prog) || !elf_prog) {
		err = PTR2ERR(elf_prog);
		goto err_out;
	}

	/* Load program interpreter/dynamic loader */
	if (elf_prog->interp.required) {
		uk_pr_debug("%s: Loading program interpreter %s...\n",
			    elf_prog->name, elf_prog->interp.path);
		elf_prog->interp.prog = do_elf_load_vfs(a,
							elf_prog->interp.path,
							"<interp>", true);
		if (unlikely(PTRISERR(elf_prog->interp.prog) ||
			     !elf_prog->interp.prog)) {
			err = PTR2ERR(elf_prog->interp.prog);
			uk_pr_err("%s: Failed to load program interpreter %s: %s\n",
				  elf_prog->name, elf_prog->interp.path,
				  strerror(-err));
			goto err_unload_prog;
		}
	}

	return elf_prog;

err_unload_prog:
	elf_unload(elf_prog);
err_out:
	return ERR2PTR(err);
}
#endif /* CONFIG_HAVE_VFS */
