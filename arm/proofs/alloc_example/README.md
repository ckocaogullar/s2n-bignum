# From the allocator contracts to linked theorems

This directory has the proofs of two small clients of `malloc` and `free`,
first against abstract contracts for the allocator and then linked with
newlib-nano's allocator and a bare-metal `_sbrk_r`. The clients and their
binary are described in `../../alloc_example/README.md`. The last step,
`linked.ml`, gives theorems about the three pieces of code together, with
no contract left as a hypothesis.

## The chain

| Step | File | Definitions and theorems | What the theorems assume |
|---|---|---|---|
| Interface | `../utils/alloc_contract.ml` | `allocator_model`, `malloc_contract`, `free_contract`, `sbrk_model`, `sbrk_contract`, `errno_location_contract`; `ALLOCATOR_MODEL_SATISFIABLE` | |
| Clients | `copy_sum.ml`, `alloc_free_alloc.ml` | `COPY_SUM_CORRECT`, `ALLOC_FREE_ALLOC_CORRECT` | `allocator_model`, `malloc_contract`, `free_contract` |
| newlib-nano | `../newlib_nano/nano_model.ml` | `NANO_ALLOCATOR_MODEL` | `sbrk_model` |
| | `../newlib_nano/nano_malloc.ml` | `NANO_MALLOC_CORRECT` | `sbrk_model`, `sbrk_contract`, `errno_location_contract`, the `int rem` bound |
| | `../newlib_nano/nano_free.ml` | `NANO_FREE_CORRECT` | `sbrk_model` |
| Stub | `../newlib_nano/sbrk_stub.ml` | `SBRK_STUB_CORRECT`, `ERRNO_STUB_CORRECT` | |
| Linking | `linked.ml` | `NANO_STUB_ALLOCATOR`, `COPY_SUM_LINKED_CORRECT`, `ALLOC_FREE_ALLOC_LINKED_CORRECT` | |

Each row also assumes where its code and data are, and that they are
disjoint from each other.

1. `alloc_contract.ml` specifies the allocator by an abstract state `h`, a
   refinement predicate `heap_repr h s` over the memory it owns (a list of
   regions), its live blocks `live h`, and the functions `alloc` and
   `free` that give the result and the next state. `allocator_model` has
   the axioms, and `ALLOCATOR_MODEL_SATISFIABLE` shows that a bump
   allocator satisfies them. `malloc_contract` and `free_contract` say, as
   `ensures` properties of the code at an address read from the GOT, what
   `malloc` and `free` do to the state: for correctness only, with the
   owned regions and a stack window in the frame, and the contents of the
   other live blocks kept. `_sbrk_r` gets a contract of the same kind over
   an abstract break, and `__errno_location` a trivial one.
2. `COPY_SUM_CORRECT` and `ALLOC_FREE_ALLOC_CORRECT` hold for any
   allocator that meets the three contracts: everything about it is
   universally quantified. The calls are simulated with the tactics of
   `../utils/alloc_call.ml`.
3. `../newlib_nano` transcribes the pinned object of newlib-nano's
   `nano-mallocr.c` (standalone build) and defines its model:
   `nano_repr` is the free list in memory as a list segment
   (`common/listseg.ml`), the two globals, the break and the headers of
   the allocated chunks. `NANO_ALLOCATOR_MODEL` shows that the model
   satisfies `allocator_model` with alignment 8, and `NANO_MALLOC_CORRECT`
   and `NANO_FREE_CORRECT` that the compiled `malloc` and `free` meet their
   contracts for it. `malloc` assumes the contracts of `_sbrk_r` and
   `__errno_location`, and a bound on the size of the heap that comes
   from `int rem` (see `../newlib_nano/README.md`).
4. `../../newlib_nano/stub` has a bare-metal `_sbrk_r`, a bump over
   `[__heap_start,__heap_limit)`, and `__errno_location`.
   `SBRK_STUB_CORRECT` and `ERRNO_STUB_CORRECT` show that they meet their
   contracts.
5. `linked.ml` puts these together. `NANO_STUB_ALLOCATOR` discharges the
   sbrk and errno hypotheses of `NANO_MALLOC_CORRECT` with the stub, and
   so gives `allocator_model`, `malloc_contract` and `free_contract` for
   newlib-nano with the stub. Instantiating the client theorems with it
   gives `COPY_SUM_LINKED_CORRECT` and `ALLOC_FREE_ALLOC_LINKED_CORRECT`.

## The linked theorems

Both are `ensures` theorems with no hypotheses, and their statements do not
mention any of the contracts. The precondition says that:

 - the image of the clients is loaded at `pc`, that of newlib-nano at
   `npc` and the code of the stub at `spc`, each with
   `aligned_bytes_loaded`;
 - the GOT slots of the clients for `malloc` and `free` hold
   `npc + nano_fn_malloc` and `npc + nano_fn_free`, and those of
   newlib-nano for `_sbrk_r` and `__errno_location` hold `spc` and
   `spc + 48`;
 - the memory represents some state `h` of newlib-nano, by `nano_repr`
   with the break of the stub (`sbrk_stub_brk_repr`) as the state of sbrk,
   and the live blocks of `h` have contents `cont`;
 - the PC is at the client and the arguments are in place.

The postconditions are those of the client theorems with `nano_alloc` and
`nano_free` for `alloc` and `free`. `copy_sum` returns -1 if
`nano_alloc (word heap_limit) h (val n)` gives a null pointer, and
otherwise the sum of the input bytes modulo 2^64. The live blocks of `h`
keep their contents. The frame is the registers that the ABI lets a call
change, X18 (and X30 for the tail call of `alloc_free_alloc`), 112 bytes
of stack, and the memory that newlib-nano and the stub own: the globals
`__malloc_free_list` and `__malloc_sbrk_start`, `errno`, the heap and the
break.

The hypotheses are about the layout:

 - both images are at multiples of 4096, the image of the clients and the
   16 bytes of globals after the GOT of newlib-nano do not wrap around,
   and the code of the stub is 4-byte aligned;
 - each ADR of the stub reaches its target (`adr_within_bounds`);
 - the heap `[heap_start,heap_limit)` does not start at 0 and is smaller
   than `2^31 + 16` bytes, the `int rem` bound;
 - the memory that newlib-nano owns and the 112 bytes of stack are
   disjoint from each other and from the image of the clients, its GOT
   slots, the image of newlib-nano with its GOT and the input of
   `copy_sum`;
 - the code of the stub lies between the code of newlib-nano and its GOT.

The last one comes from the contracts, which fix the code and constant
data of the allocator as the contents `ev` of one region `(ea,el)`. That
region has to hold the code of newlib-nano, its GOT and the code of the
stub, and must not overlap the globals, which directly follow the GOT.
`linked.ml` takes the `0x20010` bytes from `npc` to the globals, and puts
the stub in the gap between the end of the code at `npc + 0x6bc` and the
GOT at `npc + 0x20000`. `ENSURES_REGION_CONTENTS` in `../utils/link.ml`
then removes `ev` from the statements: it splits the goal on the contents
of the region, with a state that has them, and the facts that the
contracts need about `ev` follow from the images and GOT slots in that
state.

`NANO_STUB_REPR_START` shows that the precondition can be met at the start
of a program: with both globals 0, as `.bss`, and the break at
`heap_start`, as the data of the stub has it, the memory represents the
empty heap `([],[],word 0,word heap_start)`, which has no live blocks.
`LINKED_LAYOUT_EXAMPLE` checks the hypotheses on the layout for one
concrete memory map, with the stub at `npc + 0x700`.

Checking `linked.ml` in a fresh session takes about eight minutes: two for
`../base.ml` and six for the files that `linked.ml` loads, mostly
`../newlib_nano/nano_malloc.ml`. The proofs in `linked.ml` itself take a
few seconds.

## Open items

 - The real `_LIBC` build. The proofs are about the standalone build of
   `nano-mallocr.c`, without `_LIBC`, compiled with the Linux cross
   compiler: `malloc(size)` and `free(ptr)` directly, `_sbrk_r(incr)`
   with no reentrancy argument, and `errno` through glibc's
   `__errno_location`. The newlib that a bare-metal program links against
   is built with `_LIBC`, where `malloc` and `free` call `_malloc_r` and
   `_free_r` with a reentrancy pointer, take `__malloc_lock` and
   `__malloc_unlock`, and set `errno` in the reentrancy structure. That
   needs newlib built for `aarch64-elf`, and a toolchain for it is not set
   up yet. The client theorems and the contracts should carry over, but
   the transcription, the proofs of `malloc` and `free`, and the stub
   would have to be redone, with contracts for the lock functions.
 - Safety. The contracts are for functional correctness. They say nothing
   about the memory accesses of the allocator in the `events` trace, so
   the linked theorems do not show that the program only touches memory
   it may. That needs safety and full contracts, as
   `memset_safety_contract` in `../utils/mlkem_native_libc.ml` has for
   `memset`, and the client proofs and the proofs of newlib-nano would
   need to prove them. Per-block memory safety would need allocation
   events or a separate ghost trace, which changes common code.
 - Constant time. Nothing here is about constant time. The open question
   from the design is whether the initial state `h` of the allocator
   counts as public.

Smaller limits of the current theorems:

 - the heap is below `2^31 + 16` bytes, because of `int rem`;
 - blocks are 8-aligned, which is what newlib-nano gives, although C asks
   for the alignment of `max_align_t`, 16 on AArch64;
 - `free` of anything other than 0 or a live block is excluded by the
   precondition of `free_contract`, so the path of `free` that detects a
   double free and sets `errno` is not covered;
 - the stub has to sit in the gap of newlib-nano's image, as above.
   `NANO_FREE_CORRECT` takes the region `(ea,el)` to start at the image
   of newlib-nano, so other places for the stub need a lemma that widens
   the region of a contract;
 - `../utils/alloc_call.ml` and `../utils/regions_call.ml` were written
   separately and both have lemmas about the frame of the owned regions,
   under different names. They should be merged before going upstream.
