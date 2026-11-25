// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// The two functions that newlib-nano's malloc calls in its standalone build,
// for a bare-metal system with one thread:
//
//    extern void *_sbrk_r(ptrdiff_t incr);
//    extern int *__errno_location(void);
//
// The heap is the region [__heap_start,__heap_limit), whose bounds the
// linker script defines. _sbrk_r is a bump allocator over it: the break
// starts at __heap_start, and _sbrk_r(incr) moves it up by incr bytes and
// returns its old value, or returns (void *)-1 and leaves it where it is if
// it would pass __heap_limit. A negative incr counts as a huge one, so the
// heap never shrinks. __errno_location returns the address of errno.
// ----------------------------------------------------------------------------

#include <stddef.h>

extern char __heap_start[], __heap_limit[];

char *__sbrk_break = __heap_start;

int __errno_value;

void *_sbrk_r(ptrdiff_t incr)
{
  char *prev = __sbrk_break;

  if ((size_t)incr > (size_t)(__heap_limit - prev))
    return (void *)-1;
  __sbrk_break = prev + incr;
  return prev;
}

int *__errno_location(void)
{
  return &__errno_value;
}
