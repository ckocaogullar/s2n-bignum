# newlib-nano's malloc and free

This directory has proofs about the memory allocator of newlib-nano,
`malloc` and `free` in `newlib/libc/stdlib/nano-mallocr.c`, compiled for
AArch64: the transcription of the compiled code and the theorems for
simulating it, the model of the allocator as an instance of
`allocator_model` (`nano_model.ml`), and the proofs that `sbrk_aligned`,
`malloc` and `free` meet their contracts (see the sections of those
names below). It also has the proofs of the bare-metal `_sbrk_r` and
`__errno_location` that `../alloc_example/linked.ml` links with them (see
"The stub" below).

## Source of the code

`../../newlib_nano/nano.o` is a pinned object file, copied unchanged. It
was compiled from `nano-mallocr.c` of the newlib-cygwin repository
(<https://sourceware.org/git/newlib-cygwin.git>) at commit
`51fc50b510990e2196ecf77e0652057ac668ec79` (git blob `030be44a`). The
build is standalone, without `_LIBC`, with gcc 12.2.0 (Debian 12.2.0-14,
as recorded in the `.comment` section) at `-O2 -fno-builtin`, with
`-DDEFINE_MALLOC -DDEFINE_FREE` and a header that declares `_sbrk_r`
force-included. Its SHA-256 is

```
7748ef0f302dbe0a86d9ee9ea92acb6dee22141ca9a968d4fe1978bdf07bc3c0  nano.o
```

The object has three functions: `sbrk_aligned` (static, 0x7c bytes),
`malloc` (0x200 bytes) and `free` (0x10c bytes). They call two undefined
functions, `_sbrk_r` and `__errno_location` (glibc's `errno`, since the
build is standalone), and use two 8-byte globals in `.bss`,
`__malloc_sbrk_start` and `__malloc_free_list`.

## From the object to the image

The code of `nano.o` cannot be used as it is. Its calls of `_sbrk_r` and
`__errno_location` are `BL` instructions with `R_AARCH64_CALL26`
relocations against undefined symbols, and it reaches the globals with
ADRP and ADD or LDR/STR instructions with relocations against `.bss`
(`R_AARCH64_ADR_PREL_PG_HI21`, `R_AARCH64_ADD_ABS_LO12_NC` and
`R_AARCH64_LDST64_ABS_LO12_NC`). `define_from_elf` rejects any
relocation, and the relocations that `define_assert_relocs_from_elf`
accepts (see `common/elf.ml`) do not include LDST64, which two of the
accesses to `.bss` use. Extending them would be a change to shared
infrastructure, and would still leave the calls as direct branches to
symbolic addresses.

The object is therefore linked into a small shared object, as the
mlkem-native binaries are, and that is transcribed in the same way as
`../../mlkem_native/gcc12_O2/libmlkem.S` (see "The whole binary" in
`../../mlkem_native/README.md`). In the shared object, the calls go
through the procedure linkage table (PLT) and the global offset table
(GOT), as the contracts of external functions in
`../utils/mlkem_native_libc.ml` expect, and the globals have addresses in
its second segment.

The files, in `../../newlib_nano`:

 - `nano.o`, the pinned object;
 - `compile.sh` links it with GNU ld into `libnano.so`, which is
   committed. Nothing is compiled from C;
 - `gen_libnano_s.py`, adapted from `../../mlkem_native/gen_libmlkem_s.py`,
   writes the transcription `libnano.S` from `libnano.so`. It is the start
   of the first segment, from address 0 to the end of `.text`: the ELF
   header and dynamic linking information as `.quad` directives, and the
   PLT and the code as instructions, except that the ADRP instructions are
   given as words. It fails unless the assembled text is the image;
 - `build.sh` assembles `libnano.S` into `libnano.o`, the file that
   `nano_image.ml` reads. It is the only step needed before loading the
   proofs;
 - `check.sh` checks the transcription (below);
 - `stack_use.py` measures the stack use (below).

To regenerate everything from `nano.o`, from the repository root:

```
bash arm/newlib_nano/compile.sh
python3 arm/newlib_nano/gen_libnano_s.py arm/newlib_nano/libnano.so \
  > arm/newlib_nano/libnano.S
bash arm/newlib_nano/build.sh
bash arm/newlib_nano/check.sh
```

## Checking the transcription

`check.sh` exits with 0 only if:

 - `nano.o` has the SHA-256 above;
 - `libnano.o` is the assembly of `libnano.S`;
 - the `.text` of `libnano.o` is the start of the first segment of
   `libnano.so`, from address 0 (`../../mlkem_native/check_transcription.py`
   in its whole-image mode);
 - the code of `libnano.so` is the code of `nano.o` with each of its 19
   relocations applied, and is otherwise byte-for-byte the same
   (`check_transcription.py` here). The relocated words are computed from
   the relocation entries of `nano.o` for the address that `libnano.so`
   gives to the `.bss` of `nano.o` and the addresses of its PLT entries for
   the two undefined functions, so the check does not rely on the linker;
 - the PLT header and the two PLT entries have the standard form, and each
   entry loads its target from the GOT slot that the `R_AARCH64_JUMP_SLOT`
   relocation of its function names;
 - the functions and globals are at their addresses in `nano.o` relative
   to `.text` and `.bss`, with the same sizes;
 - `layout.ml` gives exactly these addresses and sizes, and the size of
   the image.

## The layout

The theorems assume that the image is loaded at an address `pc` that is
a multiple of 4096. The names in `layout.ml` are offsets from `pc`, for
`common/layout.ml`. They
all start with `nano_` because an installed name is replaced by its value
wherever it occurs as an identifier in a term parsed afterwards, so a
name such as `free` would capture the variables and constants of that
name in other files. The functions have `nano_fn_` for the same reason:
`nano_free` and `nano_sbrk_aligned` are constants of the allocator model
in `nano_model.ml`, which is loaded together with the image.

| Name | Value | |
|---|---|---|
| `nano_size` | 0x6bc | size of the image |
| `nano_plt_sbrk_r` | 0x310 | PLT entry of `_sbrk_r` (`_size` 0x10) |
| `nano_plt_errno_location` | 0x320 | PLT entry of `__errno_location` (`_size` 0x10) |
| `nano_fn_sbrk_aligned` | 0x330 | `sbrk_aligned` (`_size` 0x7c) |
| `nano_fn_malloc` | 0x3b0 | `malloc` (`_size` 0x200) |
| `nano_fn_free` | 0x5b0 | `free` (`_size` 0x10c) |
| `nano_got_sbrk_r` | 0x20000 | GOT slot of `_sbrk_r` |
| `nano_got_errno_location` | 0x20008 | GOT slot of `__errno_location` |
| `nano_sbrk_start` | 0x20010 | `__malloc_sbrk_start` |
| `nano_free_list` | 0x20018 | `__malloc_free_list` |

The GOT and `.bss` are outside the image, in the page at `pc + 0x20000`,
which is what the ADRP instructions of the code and of the PLT compute.
In `libnano.so` the GOT slots point to the PLT header, for lazy binding;
proofs take their contents, the addresses of `_sbrk_r` and
`__errno_location`, as hypotheses, so the PLT header is never run.

Labels inside the functions are added with `layout_labels`;
`check_transcription.py` only checks that a label is on an instruction of
its function. So far there are two, for the loop of `free` that walks the
free list: `nano_fn_free_loop` (offset 0x30) and `nano_fn_free_loop_test`
(offset 0x38).

## The image in HOL Light

`nano_image.ml` loads `layout.ml` and defines:

 - `newlib_nano_mc`, the bytes of the image, read from `libnano.o` with
   `define_from_elf`, and `LENGTH_NEWLIB_NANO_MC`, its length, which it
   checks against `nano_size`;
 - `NEWLIB_NANO_EXEC`, the execution theorem for `ARM_STEPS_TAC` and the
   other simulation tactics, made with `ARM_MK_EXEC_RANGES_RULE` of
   `../utils/mlkem_native_image.ml`. It decodes the two PLT entries and the
   three functions (234 instructions) at `pc + offset` for an image loaded
   at `pc`, from the assumption `aligned_bytes_loaded s (word pc)
   newlib_nano_mc`. The other bytes are not decoded, so a simulation that
   reaches them fails;
 - `NEWLIB_NANO_PLT_SBRK_R` and `NEWLIB_NANO_PLT_ERRNO_LOCATION`: from
   `pc + nano_plt_g`, with `f` in the GOT slot `pc + nano_got_g`, the PLT
   entry reaches `PC = f` with X16 the address of the slot and X17 = `f`,
   changing only PC, X16, X17 and `events`. They assume only
   `aligned 4096 (word pc:int64)`.

A proof about a function in the image follows the proofs of the
mlkem-native image (e.g. `../mlkem_native/gcc12_O2/shake128x4_release_*.ml`):

 - the hypotheses include `aligned 4096 (word pc:int64)`, and that what the
   function writes (its stack window and the allocator's memory) is
   disjoint from the image, the GOT slots and `.bss`;
 - reads of the GOT slots and globals are stated as
   `read (memory :> bytes64(word(pc + nano_free_list))) s = ...` and
   rewritten with `SPECL [`pc:num`; `nano_free_list:num`] WORD_ADD`
   before the simulation;
 - `MLKEM_NATIVE_ADRP_TAC` is applied after each ADRP step. The page
   becomes `word_add (word pc) (word 131072)`, and the loads and stores of
   the globals are then at `word_add (word pc) (word 131088)`
   (`nano_sbrk_start`) and `word_add (word pc) (word 131096)`
   (`nano_free_list`);
 - a call through the PLT is simulated with `LIBC_PLT_TAC` and
   `LIBC_CALL_TAC` of `../utils/mlkem_native_libc.ml`, with a contract for
   `_sbrk_r` or `__errno_location` in the style of `memset_contract`, or
   with the two PLT theorems above.

## Stack use

Measured by `../../newlib_nano/stack_use.py libnano.so`, which follows
every path through each function from its entry, keeping the offset of SP
from its value at the entry, and checks that the paths agree, that every
load and store through SP is inside the frame, and that SP is restored at
each return. In bytes below the SP at the entry:

| Function | Own frame | With its callees in the image | SP at the external calls |
|---|---|---|---|
| `sbrk_aligned` | 32 | 32 | `_sbrk_r`: entry SP - 32 (3 calls) |
| `malloc` | 48 | 80 | `_sbrk_r`: - 48 (1 call), - 80 (in `sbrk_aligned`); `__errno_location`: - 48 (2 calls) |
| `free` | 16 | 16 | `__errno_location`: - 16 (1 call) |

`malloc` calls `sbrk_aligned` with SP 48 bytes below its entry SP, so its
total is 48 + 32 = 80. `free` uses the stack only on the path that finds a
double free and sets `errno`; the other paths use none. The frames hold
the frame record (X29 and X30) and the callee-saved registers that the
function uses: X19 to X22 for `malloc` and X19 and X20 for `sbrk_aligned`.
Every frame is a multiple of 16, so SP stays 16-aligned at the calls. The
stack window of a contract is therefore 80 bytes for `malloc`, 32 for
`sbrk_aligned` and 16 for `free`, plus whatever the contracts of `_sbrk_r`
and `__errno_location` allow those functions to use below the SP of the
call.

## sbrk_aligned

`nano_sbrk_aligned.ml` proves `NANO_SBRK_ALIGNED_CORRECT`, the behaviour of
`sbrk_aligned` in the image, assuming `sbrk_contract` and `sbrk_model` from
`../utils/alloc_contract.ml` for the address of `_sbrk_r` in the GOT. It is
a lemma for the proof of `malloc` and is stated in terms of the abstract
break `b` of `sbrk_contract`, not of any model of the heap. With
`p = 8 * (val b + 7) DIV 8`, `b` rounded up to a multiple of 8, a call for
`n` bytes:

 - first records the break in `__malloc_sbrk_start`, with `_sbrk_r(0)`, if
   it was 0;
 - returns `p` and moves the break to `p + n`, if `p + n` is at most the
   limit. If `b` is not a multiple of 8, it takes a second call of
   `_sbrk_r` for the `p - b` bytes of padding;
 - otherwise returns -1. The break is then `b` if the first call of
   `_sbrk_r`, for `n` bytes, failed, but `b + n` if only the second one did.
   The `n` bytes from `b` are then lost to the heap. That needs an unaligned
   `b` with `b + n <= limit < p + n`, so it cannot happen when `n` and the
   limit are multiples of 8.

`sbrk_aligned` is static, so gcc's interprocedural register allocation may
let `malloc` keep values across a call of it in registers that the ABI does
not preserve. The frame of the theorem therefore lists what `sbrk_aligned`
itself may change: the registers that `sbrk_contract` lets `_sbrk_r`
change, except X30, which `sbrk_aligned` saves and restores; its 32-byte
frame and the `sk` bytes below it that `_sbrk_r` may use, as one region of
`sk + 32` bytes below the stack pointer; `__malloc_sbrk_start`; and the
regions of `_sbrk_r`.

The proof uses the call tactic `REGIONS_CALL_TAC` of
`../utils/regions_call.ml`, which handles the frame of the regions of
`_sbrk_r` and carries `brk_repr` from one call to the next with the frame
property in `sbrk_model`. It takes about a minute.

## malloc

`nano_malloc.ml` proves `NANO_MALLOC_CORRECT`: `malloc` in the image, at
`pc + nano_fn_malloc`, meets `malloc_contract` of `../utils/alloc_contract.ml`
with the allocator of `nano_model.ml`, that is with `nano_regions`,
`nano_repr`, `nano_live` and `nano_alloc limit`. The calls of `_sbrk_r` and
`__errno_location` go through the PLT to the addresses in the GOT, which are
assumed to meet `sbrk_contract` (with `sbrk_model`) and
`errno_location_contract`; the calls of `sbrk_aligned` use
`NANO_SBRK_ALIGNED_CORRECT`. The other hypotheses are:

 - `val limit - val start < 2 EXP 31 + 16`, the bound on the sbrk region
   that `int rem` needs (see below);
 - `~(start = word 0)`, which the model's invariant needs;
 - the image, the two GOT slots and the code and data of `_sbrk_r` and
   `__errno_location` lie in the region `(ea,el)` of the contract, and
   `ev`, the contents of that region, fixes the code and the GOT slots;
 - the two globals, `errno` (4 bytes) and the sbrk region are disjoint
   from each other, and the globals and `errno` from the regions of
   `_sbrk_r`.

The stack window of the contract is `sk + 80` bytes: the 48-byte frame of
`malloc`, the 32 bytes of `sbrk_aligned` and the `sk` bytes that
`sbrk_contract` lets `_sbrk_r` use.

The proof follows the paths of the code. A request whose chunk size
reaches `MAX_ALLOC_SIZE` sets `errno`. Otherwise the first-fit loop
(`NANO_MALLOC_WALK`) skips the free chunks that are too small; the first
chunk that fits is taken whole if what is left is below `MALLOC_MINCHUNK`
(16 bytes) and split otherwise, at the head of the list (writing
`__malloc_free_list`) or after another chunk (writing its next pointer).
If no chunk fits, `malloc` calls `sbrk_aligned` for the chunk size; if that
fails it walks to the last free chunk (`NANO_MALLOC_LAST`), reads the break
with `_sbrk_r(0)` and, if the last chunk ends there, asks `sbrk_aligned`
for the bytes it lacks, grows it and unlinks it, from `__malloc_free_list`
or from the chunk before it. Every other failure sets `errno` to `ENOMEM`.
`NANO_SBRK_ALIGNED_EQ` restates `nano_sbrk_aligned` of the model in the
form of the postcondition of `NANO_SBRK_ALIGNED_CORRECT`.

Facts about the heap are carried through the simulation in two ways. Until
`malloc` writes the heap, the bytes of the whole sbrk region are a ghost
value, from which `NANO_HEAP_FRAME` gives the free list, the headers of the
allocated chunks and the contents of the live blocks in any state with the
same bytes there. Each piece of code that writes the heap is a separate
lemma that carries an arbitrary predicate J of the state through its
stores, given that J only depends on bytes outside them
(`ENSURES_FRAME_INVARIANT`); the `_FRAME` lemmas show this for the parts of
the free list, the headers and the live blocks that the stores miss. The
file takes about three minutes after its dependencies, which take about
100 seconds.

## int rem

The first-fit loop computes

```
int rem = r->size - alloc_size;
```

in 32 bits, from 64-bit sizes: `subs w0, w0, w1` and `b.mi` to skip the
chunk if `rem < 0`, `cmp w0, #15` and `b.le` to take it whole if
`rem < MALLOC_MINCHUNK`, and `sxtw` to make `rem` the size of the chunk
split off. For a chunk of `m` bytes and a request of chunk size `k`, which
is at least 16 and below `2^31` after the `MAX_ALLOC_SIZE` check, `rem` is
`m - k` reduced to the signed 32-bit range. It is the exact difference when
`m < k + 2^31` (`NANO_REM32`); for larger chunks `m - k` is at least
`2^31`, out of the range of an `int`. The weakest bound on chunk sizes
under which the loop agrees with the model for every request is therefore
`m < 2^31 + 16`, for `k = 16`, that is `m <= 2^31 + 8` for sizes that are
multiples of 8. Every free chunk lies in the sbrk region, so the theorem
assumes `val limit - val start < 2 EXP 31 + 16`, which gives it.

Without the bound, the code and the model disagree:

 - a chunk of `2^31 + 16` bytes and `malloc(8)` (`k = 16`): `rem` is
   `2^31`, which is `-2^31` as an `int`, so the loop skips a chunk that
   fits and would be split. If no other chunk fits, `sbrk_aligned` fails,
   and this chunk is the last one and ends at the break, `malloc` computes
   `alloc_size -= p->size` in 64 bits, which wraps around to
   `2^64 - 2^31`, and asks `sbrk_aligned` for that many bytes. That is
   outside `sbrk_contract`, which requires `incr < 2^63`;
 - a chunk of `k + 2^32 + 16` bytes: `rem` is 16, so the loop splits the
   chunk and gives back a free chunk of 16 bytes, where the model gives
   back `2^32 + 16`. The other `2^32` bytes are lost to the heap.

## free

`nano_free.ml` proves `NANO_FREE_CORRECT`: `free` in the image, at
`pc + nano_fn_free`, meets `free_contract` with the allocator of
`nano_model.ml`, for any sbrk region and regions of `_sbrk_r` that satisfy
`sbrk_model`, if `__malloc_free_list` and `__malloc_sbrk_start` are
outside the sbrk region and `__malloc_free_list` is outside the regions of
`_sbrk_r`. The code and data of the contract are a region `(word pc, el)`
that starts with the image. `free_contract` only allows `p` to be 0 or a
live block (D4), so the path that finds a double free and calls
`__errno_location` is never taken. The theorem therefore needs no contract
for `__errno_location`, and holds for any stack window, since the other
paths do not use the stack.

`free(p)` returns at once for `p` = 0. Otherwise the chunk at `p - 8` goes
back into the address-ordered free list in one of three ways, each a lemma
about the code: the list is empty (`NANO_FREE_EMPTY_LIST`); the chunk is
below the head and becomes the new head, merged with the old one if they
are adjacent (`NANO_FREE_BEFORE_HEAD`); or `free` walks to the last chunk
at or below it and links it after that one, merging it with its
neighbours where they are adjacent (`NANO_FREE_AFTER_WALK`). The walk runs
once for each chunk at or below the one freed, a number known from the
abstract state, so it is proved with `ENSURES_WHILE_UP_TAC` and an index
into the list (`LIST_SPLIT_WALK` in `common/listseg.ml`).

The code lemmas only describe the words that `free` writes. The rest of
`nano_repr`, the client's blocks and the parts of the free list that `free`
does not touch are carried over with `ENSURES_FRAME_INVARIANT`, using
`nano_inv` to keep them apart from the words written. The file takes
about 30 seconds after its dependencies.

## The stub

`sbrk_stub.ml` proves `SBRK_STUB_CORRECT` and `ERRNO_STUB_CORRECT`: the
bare-metal `_sbrk_r` and `__errno_location` of `../../newlib_nano/stub`
meet `sbrk_contract`, with `sbrk_model` for the break kept in
`__sbrk_break`, and `errno_location_contract`. The code is read from the
relocatable object, so the theorems hold wherever the linker places the
code and the variables, within the range of the ADR instructions (see
`../../newlib_nano/stub/README.md`).

`../alloc_example/linked.ml` uses them to discharge the hypotheses of
`NANO_MALLOC_CORRECT` about `_sbrk_r` and `__errno_location`, and links the
result with the clients in `../alloc_example`. `../alloc_example/README.md`
describes the linked theorems.
