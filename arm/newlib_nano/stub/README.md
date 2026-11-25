# A bare-metal `_sbrk_r` and `__errno_location`

In its standalone build, newlib-nano's `malloc` calls two functions that it
does not define: `_sbrk_r`, to get more memory, and `__errno_location`, to set
`errno`. This directory has small versions of both for a bare-metal system
with one thread. `../../proofs/newlib_nano/sbrk_stub.ml` proves that they meet
`sbrk_contract` and `errno_location_contract` of
`../../proofs/utils/alloc_contract.ml`.

The heap is the region `[__heap_start, __heap_limit)`, whose bounds the linker
script defines. The variable `__sbrk_break` holds the break, which starts at
`__heap_start`. `_sbrk_r(incr)` moves the break up by `incr` bytes and returns
its old value, or returns `(void *)-1` and leaves it where it is if it would
pass `__heap_limit`. A negative `incr` counts as a huge one, so the heap never
shrinks. `__errno_location` returns the address of the variable
`__errno_value`.

## Files

- `sbrk_stub.c` is the source.
- `compile.sh` compiles it with gcc 12 at `-O2` into `sbrk_stub.elf`, which is
  committed.
- `sbrk_stub.S` is the transcription of `sbrk_stub.elf`.
- `build.sh` assembles `sbrk_stub.S` into `sbrk_stub.o`, the object file that
  the proofs read. Run it from the repository root before the proofs. It does
  not depend on any other build script in `arm/newlib_nano`.
- `check.sh` exits with status 0 only if `sbrk_stub.o` has the same sections,
  code, data, relocations and global symbols as `sbrk_stub.elf`.

## The code model

`compile.sh` uses the tiny code model, so the code computes the addresses of
`__sbrk_break`, `__heap_limit` and `__errno_value` with ADR, whose relocation
the ELF loader of the proofs handles. With the default small model, the loads
and stores would use relocations that it does not handle. The cost is that the
three symbols must be within 1 MiB of the code; the theorems state this as
`adr_within_bounds` for each ADR (see `../../proofs/utils/adr.ml`).

The proofs read only the code, so the starting value of the break is outside
them: a caller's theorem has to assume that `__sbrk_break` holds
`__heap_start` when the program starts, as the data of `sbrk_stub.elf` says.
`NANO_STUB_REPR_START` in `../../proofs/alloc_example/linked.ml` shows that
this memory, with the two globals of newlib-nano 0, represents the empty heap.
