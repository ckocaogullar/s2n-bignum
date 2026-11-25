// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// A bare-metal _sbrk_r and __errno_location for newlib-nano's malloc
//
//    extern void *_sbrk_r(ptrdiff_t incr);
//    extern int *__errno_location(void);
//
// This is a transcription of sbrk_stub.elf, which compile.sh compiles from
// sbrk_stub.c with gcc 12 at -O2, and check.sh checks that the two have the
// same code, data, relocations and global symbols. The code computes the
// addresses of the variables __sbrk_break and __errno_value, and of the end
// __heap_limit of the heap, with ADR, so they must be within 1 MiB of it.
// __sbrk_break holds the break, which starts at __heap_start.
//
// Standard ARM ABI: X0 = incr, returns X0
// ----------------------------------------------------------------------------

        .text
        .p2align 4

// void *_sbrk_r(ptrdiff_t incr)

        .globl  _sbrk_r
        .type   _sbrk_r, %function
_sbrk_r:
        adr     x3, __sbrk_break
        mov     x1, x0
        adr     x2, __heap_limit
        ldr     x0, [x3]                // the old break
        sub     x2, x2, x0              // the room left
        cmp     x2, x1
        b.cc    .Lsbrk_fail
        add     x1, x0, x1
        str     x1, [x3]
        ret
.Lsbrk_fail:
        mov     x0, #-1
        ret
        .size   _sbrk_r, .-_sbrk_r

// int *__errno_location(void)

        .globl  __errno_location
        .type   __errno_location, %function
__errno_location:
        adr     x0, __errno_value
        ret
        .size   __errno_location, .-__errno_location

// The variables

        .data
        .p2align 3
        .globl  __sbrk_break
        .type   __sbrk_break, %object
        .size   __sbrk_break, 8
__sbrk_break:
        .xword  __heap_start

        .bss
        .p2align 2
        .globl  __errno_value
        .type   __errno_value, %object
        .size   __errno_value, 4
__errno_value:
        .zero   4
