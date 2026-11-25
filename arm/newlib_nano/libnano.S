// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// The code of newlib-nano's malloc and free (gcc 12, -O2)
//
// This is a transcription of libnano.so, which compile.sh links from the
// pinned newlib-nano object nano.o (see ../proofs/newlib_nano/README.md),
// as loaded at an address that is a multiple of 4096: the start of its
// first segment, from address 0 to the end of the code. The ELF header and
// dynamic linking information at the start are given as data, and the
// procedure linkage table and the code as instructions. The ADRP
// instructions, which compute addresses of pages relative to that of the
// instruction, are given as words. The labels are named after the addresses
// in the binary. It was written by gen_libnano_s.py, and check.sh checks it
// against nano.o.
// ----------------------------------------------------------------------------

        .text
        .balign 4

// ELF header and dynamic linking information (0x0 to 0x2f0)

        .quad   0x00010102464c457f
        .quad   0x0000000000000000
        .quad   0x0000000100b70003
        .quad   0x0000000000000000
        .quad   0x0000000000000040
        .quad   0x00000000000103f0
        .quad   0x0038004000000000
        .quad   0x0010001100400005
        .quad   0x0000000500000001
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000780
        .quad   0x0000000000000780
        .quad   0x0000000000010000
        .quad   0x0000000600000001
        .quad   0x000000000000fee0
        .quad   0x000000000001fee0
        .quad   0x000000000001fee0
        .quad   0x0000000000000130
        .quad   0x0000000000000140
        .quad   0x0000000000010000
        .quad   0x0000000600000002
        .quad   0x000000000000fee0
        .quad   0x000000000001fee0
        .quad   0x000000000001fee0
        .quad   0x0000000000000100
        .quad   0x0000000000000100
        .quad   0x0000000000000008
        .quad   0x000000066474e551
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000010
        .quad   0x000000046474e552
        .quad   0x000000000000fee0
        .quad   0x000000000001fee0
        .quad   0x000000000001fee0
        .quad   0x0000000000000120
        .quad   0x0000000000000120
        .quad   0x0000000000000001
        .quad   0x0000000700000003
        .quad   0x0000000500000004
        .quad   0x0000000000000003
        .quad   0x0000000000000000
        .quad   0x0000000100000000
        .quad   0x0000000200000006
        .quad   0x0000000300000003
        .quad   0x0000000600000001
        .quad   0x2012000042800084
        .quad   0x0000000300000000
        .quad   0x0d39ad3c00000006
        .quad   0x7c96f08700134796
        .quad   0x00000000bcf82c59
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001000000001
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0000001000000010
        .quad   0x0000000000000000
        .quad   0x0000000000000000
        .quad   0x0007001200000009
        .quad   0x00000000000003b0
        .quad   0x0000000000000200
        .quad   0x000c00110000003a
        .quad   0x0000000000020018
        .quad   0x0000000000000008
        .quad   0x0007001200000021
        .quad   0x00000000000005b0
        .quad   0x000000000000010c
        .quad   0x000c001100000026
        .quad   0x0000000000020010
        .quad   0x0000000000000008
        .quad   0x725f6b7262735f00
        .quad   0x00636f6c6c616d00
        .quad   0x5f6f6e7272655f5f
        .quad   0x6e6f697461636f6c
        .quad   0x5f5f006565726600
        .quad   0x735f636f6c6c616d
        .quad   0x726174735f6b7262
        .quad   0x6c6c616d5f5f0074
        .quad   0x5f656572665f636f
        .quad   0x000000007473696c
        .quad   0x0000000000020000
        .quad   0x0000000100000402
        .quad   0x0000000000000000
        .quad   0x0000000000020008
        .quad   0x0000000200000402
        .quad   0x0000000000000000
        .quad   0x0000000000000000

// The procedure linkage table and the code (0x2f0 to 0x6bc)

// .plt
        stp     x16, x30, [sp, #-16]!
        .inst   0xf00000f0  // adrp    x16, 0x1f000
        ldr     x17, [x16, #4088]
        add     x16, x16, #0xff8
        br      x17
        nop
        nop
        nop
L0310:
        .inst   0x90000110  // adrp    x16, 0x20000
        ldr     x17, [x16]
        add     x16, x16, #0x0
        br      x17
L0320:
        .inst   0x90000110  // adrp    x16, 0x20000
        ldr     x17, [x16, #8]
        add     x16, x16, #0x8
        br      x17

// sbrk_aligned (0x7c bytes)
L0330:
        stp     x29, x30, [sp, #-32]!
        mov     x29, sp
        stp     x19, x20, [sp, #16]
        .inst   0x90000114  // adrp    x20, 0x20000
        mov     x19, x0
        ldr     x0, [x20, #16]
        cbz     x0, L03a0
L034c:
        mov     x0, x19
        bl      L0310
        cmn     x0, #0x1
        b.eq    L038c
        add     x19, x0, #0x7
        and     x19, x19, #0xfffffffffffffff8
        cmp     x0, x19
        b.eq    L037c
        sub     x0, x19, x0
        bl      L0310
        cmn     x0, #0x1
        b.eq    L038c
L037c:
        mov     x0, x19
        ldp     x19, x20, [sp, #16]
        ldp     x29, x30, [sp], #32
        ret
L038c:
        mov     x19, #0xffffffffffffffff
        mov     x0, x19
        ldp     x19, x20, [sp, #16]
        ldp     x29, x30, [sp], #32
        ret
L03a0:
        bl      L0310
        str     x0, [x20, #16]
        b       L034c
        nop

// malloc (0x200 bytes)
L03b0:
        stp     x29, x30, [sp, #-48]!
        add     x1, x0, #0x7
        and     x1, x1, #0xfffffffffffffff8
        add     x1, x1, #0x8
        mov     x29, sp
        mov     x2, #0x7fffffff
        stp     x19, x20, [sp, #16]
        mov     x20, #0x10
        cmp     x1, x20
        csel    x20, x1, x20, cs
        cmp     x0, x20
        ccmp    x1, x2, #0x2, ls
        b.hi    L04fc
        stp     x21, x22, [sp, #32]
        .inst   0x90000115  // adrp    x21, 0x20000
        add     x0, x21, #0x10
        ldr     x2, [x0, #8]
        cbz     x2, L0474
        mov     w1, w20
        mov     x19, x2
        b       L0414
L0404:
        ldr     x0, [x19, #8]
        mov     x2, x19
        mov     x19, x0
        cbz     x0, L0474
L0414:
        ldr     x0, [x19]
        subs    w0, w0, w1
        b.mi    L0404
        cmp     w0, #0xf
        b.le    L04c0
        sxtw    x0, w0
        add     x1, x19, x20
        cmp     x2, x19
        b.eq    L04e0
        str     x20, [x19]
        str     x1, [x2, #8]
        str     x0, [x19, x20]
        ldr     x0, [x19, #8]
        str     x0, [x1, #8]
        add     x0, x19, #0xf
        add     x1, x19, #0x8
        and     x0, x0, #0xfffffffffffffff8
        sub     x2, x0, x1
        cmp     w0, w1
        b.ne    L04a4
L0464:
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        ldp     x29, x30, [sp], #48
        ret
L0474:
        mov     x0, x20
        bl      L0330
        mov     x19, x0
        cmn     x0, #0x1
        b.eq    L0510
        str     x20, [x0]
L048c:
        add     x0, x19, #0xf
        add     x1, x19, #0x8
        and     x0, x0, #0xfffffffffffffff8
        sub     x2, x0, x1
        cmp     w0, w1
        b.eq    L0464
L04a4:
        ldp     x21, x22, [sp, #32]
        neg     w1, w2
        sxtw    x1, w1
        str     x1, [x19, w2, sxtw]
L04b4:
        ldp     x19, x20, [sp, #16]
        ldp     x29, x30, [sp], #48
        ret
L04c0:
        ldr     x0, [x19, #8]
        cmp     x2, x19
        b.eq    L04d4
        str     x0, [x2, #8]
        b       L048c
L04d4:
        add     x21, x21, #0x10
        str     x0, [x21, #8]
        b       L048c
L04e0:
        add     x21, x21, #0x10
        str     x20, [x19]
        ldr     x2, [x19, #8]
        str     x1, [x21, #8]
        str     x0, [x19, x20]
        str     x2, [x1, #8]
        b       L048c
L04fc:
        bl      L0320
        mov     w1, #0xc
        str     w1, [x0]
        mov     x0, #0x0
        b       L04b4
L0510:
        add     x0, x21, #0x10
        ldr     x0, [x0, #8]
        cbz     x0, L0590
        nop
L0520:
        mov     x19, x0
        ldr     x0, [x0, #8]
        cbnz    x0, L0520
        ldr     x22, [x19]
        add     x22, x19, x22
        bl      L0310
        cmp     x22, x0
        b.ne    L0590
        ldr     x0, [x19]
        sub     x20, x20, x0
        mov     x0, x20
        bl      L0330
        cmn     x0, #0x1
        b.eq    L0590
        add     x21, x21, #0x10
        ldr     x0, [x19]
        ldr     x1, [x21, #8]
        add     x0, x0, x20
        str     x0, [x19]
        ldr     x0, [x1, #8]
        cbnz    x0, L0580
        b       L05a8
L0578:
        mov     x1, x0
        ldr     x0, [x0, #8]
L0580:
        cmp     x0, x19
        b.ne    L0578
        str     xzr, [x1, #8]
        b       L048c
L0590:
        bl      L0320
        ldp     x21, x22, [sp, #32]
        mov     w1, #0xc
        str     w1, [x0]
        mov     x0, #0x0
        b       L04b4
L05a8:
        str     xzr, [x21, #8]
        b       L048c

// free (0x10c bytes)
L05b0:
        cbz     x0, L063c
        .inst   0x90000103  // adrp    x3, 0x20000
        add     x4, x3, #0x10
        ldur    x2, [x0, #-8]
        sub     x0, x0, #0x8
        ldr     x1, [x4, #8]
        cmp     x2, #0x0
        add     x2, x0, x2
        csel    x0, x2, x0, lt
        cbz     x1, L0684
        cmp     x1, x0
        b.hi    L0640
L05e0:
        mov     x2, x1
        ldr     x1, [x1, #8]
        cmp     x1, #0x0
        ccmp    x1, x0, #0x2, ne
        b.ls    L05e0
        ldr     x3, [x2]
        add     x4, x2, x3
        cmp     x4, x0
        b.eq    L0624
        b.hi    L0690
        ldr     x3, [x0]
        add     x4, x0, x3
        cmp     x1, x4
        b.eq    L0670
        str     x1, [x0, #8]
        str     x0, [x2, #8]
        ret
L0624:
        ldr     x0, [x0]
        add     x3, x3, x0
        str     x3, [x2]
        add     x0, x2, x3
        cmp     x1, x0
        b.eq    L06ac
L063c:
        ret
L0640:
        ldr     x2, [x0]
        add     x4, x0, x2
        cmp     x1, x4
        b.eq    L0660
L0650:
        add     x3, x3, #0x10
        str     x1, [x0, #8]
        str     x0, [x3, #8]
        ret
L0660:
        ldp     x4, x1, [x1]
        add     x2, x4, x2
        str     x2, [x0]
        b       L0650
L0670:
        ldp     x4, x5, [x1]
        add     x1, x4, x3
        stp     x1, x5, [x0]
        str     x0, [x2, #8]
        ret
L0684:
        str     xzr, [x0, #8]
        str     x0, [x4, #8]
        ret
L0690:
        stp     x29, x30, [sp, #-16]!
        mov     x29, sp
        bl      L0320
        mov     w1, #0xc
        str     w1, [x0]
        ldp     x29, x30, [sp], #16
        ret
L06ac:
        ldp     x0, x1, [x1]
        add     x0, x0, x3
        stp     x0, x1, [x2]
        ret
