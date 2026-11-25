# Two clients of malloc and free

This directory has two small C functions that call `malloc` and `free`,
compiled into one AArch64 shared object, and the transcription of that
binary for the proofs in `../proofs/alloc_example`. They are the clients for
the allocator contracts: their proofs assume the contracts of `malloc` and
`free` and nothing about the allocator's code, which is not in the binary.
The code here is only used for the proofs and is not part of the library.

## The clients

 - `copy_sum(in, n)` (`copy_sum.c`) allocates `n` bytes with `malloc`,
   copies the `n` bytes at `in` there, adds them up from the buffer, frees
   the buffer and returns the sum modulo 2^64. If `malloc` returns NULL it
   returns -1 and does not call `free`. It calls `malloc(0)` and `free` for
   `n` = 0 as well.
 - `alloc_free_alloc(n, m)` (`alloc_free_alloc.c`) allocates `n` bytes,
   frees them and returns an allocation of `m` bytes, so that the state of
   the allocator carries from each call to the next. It passes the first
   result to `free` even if it is NULL. The second `malloc` is a tail
   call: the function restores its frame and branches to the PLT entry, so
   `malloc` returns directly to the caller of `alloc_free_alloc`.

## The proofs

`../proofs/alloc_example/copy_sum.ml` proves `COPY_SUM_CORRECT` and
`../proofs/alloc_example/alloc_free_alloc.ml` proves
`ALLOC_FREE_ALLOC_CORRECT`. Both have `allocator_model`, `malloc_contract`
and `free_contract` from `../proofs/utils/alloc_contract.ml` as
hypotheses, and hold for any allocator that meets them: the type of its
states, its regions, `heap_repr`, `live`, `alloc` and `free`, the
addresses of `malloc` and `free`, their code and data `(ea,el)` and their
stack window of `sk` bytes are all universally quantified.

 - `copy_sum` returns -1 if `malloc` returns NULL, leaving the allocator
   in the state after that `malloc`. Otherwise it returns the sum of the
   bytes modulo 2^64, and leaves the allocator in the state after freeing
   the buffer.
 - `alloc_free_alloc` returns what the second `malloc` returns, starting
   from the state that `free` left, and leaves the allocator in the state
   after it.

In both theorems the blocks that are live at the start keep their
contents. The stack is the 32 bytes of the frame of the client and the `sk`
bytes below it. The code, the GOT slots, `(ea,el)`, the input of
`copy_sum` and the stack must not overlap the regions of the allocator,
and the stack must not overlap any of the others. The calls are simulated
with the tactics in `../proofs/utils/alloc_call.ml`.

`../proofs/alloc_example/linked.ml` instantiates both theorems with
newlib-nano's allocator and the bare-metal `_sbrk_r` of
`../newlib_nano/stub`, which gives `COPY_SUM_LINKED_CORRECT` and
`ALLOC_FREE_ALLOC_LINKED_CORRECT` without the contracts as hypotheses.
`../proofs/alloc_example/README.md` describes the chain from the contracts
to those theorems.

## Files

| File | What |
|---|---|
| `copy_sum.c`, `alloc_free_alloc.c` | the clients |
| `compile.sh` | compiles them into `alloc_example.so` |
| `alloc_example.so` | the binary, committed |
| `alloc_example.S` | the transcription of the image of the binary |
| `gen_image_s.py`, `gen_layout.py` | the generators of the transcription and of the layout |
| `transcribe.sh` | runs them, writing `alloc_example.S` and `../proofs/alloc_example/layout.ml` |
| `build.sh` | assembles `alloc_example.S` into `alloc_example.o`, which the proofs read |
| `check.sh` | checks that the transcription is faithful to the binary |
| `../proofs/alloc_example/layout.ml` | the names of the addresses in the binary |
| `../proofs/alloc_example/client_image.ml` | the image `alloc_example_mc` and the decoding theorems for each client |
| `../proofs/alloc_example/copy_sum.ml`, `../proofs/alloc_example/alloc_free_alloc.ml` | the proofs of the clients |
| `../proofs/alloc_example/linked.ml` | the clients linked with newlib-nano and the stub |

From the root of s2n-bignum, `bash arm/alloc_example/build.sh` makes the
object file and `bash arm/alloc_example/check.sh` checks the transcription.
Neither compiles the C code. After a change to the sources, run
`compile.sh`, then `transcribe.sh`, and commit the binary, the
transcription and the layout.

## The binary

`compile.sh` runs

```
aarch64-linux-gnu-gcc-12 -O2 -fno-builtin -fno-tree-vectorize -fPIC -shared \
  -nostdlib copy_sum.c alloc_free_alloc.c -o alloc_example.so
```

The committed binary was built with gcc 12.4.0 (Ubuntu
12.4.0-2ubuntu1~24.04.1) and GNU ld 2.42 on AArch64 Ubuntu 24.04. Its
SHA-256 is
`32b069b6b0f789084f513b3180a7c5e6520ebc665777926f167c078c7f8d3c8c`, and
`compile.sh` gives the same bytes from any directory with that compiler.

`-fno-builtin` matters for both clients. Without it gcc removes the first
`malloc` and the `free` of `alloc_free_alloc`, as a pair that does
nothing, and turns the copy loop of `copy_sum` into a call of `memcpy`.
With `-fPIC -shared` the calls go through the procedure linkage table
(PLT), whose entries jump to the addresses in the global offset table
(GOT), and with `-nostdlib` `malloc` and `free` are left for the dynamic
linker to bind. `check.sh` checks that the GOT slots of `malloc` and
`free` are the only dynamic relocations.

## The transcription

As for the whole images in `../mlkem_native`, `alloc_example.S` transcribes
the start of the first loadable segment of the binary, from address 0 up
to the end of the code at `alloc_example_size` = 0x3d8, since there is no
read-only data. The ELF header and the dynamic linking information are
`.quad` data and the PLT and the code are instructions, except that the
ADRP instructions of the PLT are `.inst` words. It assembles to exactly the
bytes of the binary, with no relocations. The proofs take the image to be
at an address `pc` that is a multiple of 4096, as the dynamic loader puts
it, so that the PLT entry of `malloc` at `pc + plt_malloc` loads the
address of `malloc` from `pc + got_malloc`, in the read-write segment
outside the image, and likewise for `free`. `layout.ml` gives these names
and the others, such as the labels of the two loops of `copy_sum`, and
lists the code of each function and PLT entry.

The generators are copies of `../mlkem_native/gen_libmlkem_s.py` and
`../mlkem_native/gen_layout.py`, adapted to this binary:

 - the image ends with the code when the binary has no `.rodata`;
 - the size of the image is named after the binary, `alloc_example_size`;
 - a tail call of `g` has the label `tail_g`;
 - `gen_layout.py` checks that each PLT entry loads the GOT slot of its
   symbol, and lists the PLT entries;
 - there are no labels from debug information (`--dwarf`);
 - the tools default to those of the AArch64 cross toolchain.

`check.sh` uses `../mlkem_native/check_transcription.py` as it is.

## What check.sh checks

 1. `alloc_example.S` and `../proofs/alloc_example/layout.ml` are what
    `transcribe.sh` writes from the committed binary. Both record its
    SHA-256, so they fail to match after any change to the binary.
 2. The `.text` section of `alloc_example.o`, as `build.sh` assembles it,
    has no relocations and is byte for byte the image of the binary.
 3. The only dynamic relocations of the binary are the GOT slots of
    `malloc` and `free`, and `malloc` and `free` are its only undefined
    symbols.

Nothing checks automatically that the binary is what `compile.sh` gives
from the sources. Running `compile.sh` with the compiler above and seeing
that `git status` shows no change to `alloc_example.so` checks it by hand.
