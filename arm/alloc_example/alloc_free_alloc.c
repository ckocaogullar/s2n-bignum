// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ***************************************************************************
// A client of malloc and free for the allocator contracts (see README.md),
// in which the state of the allocator carries from one call to the next.
// It allocates n bytes, frees them, and returns an allocation of m bytes.
// Either allocation may return NULL, and free(NULL) does nothing.
// ***************************************************************************

#include <stddef.h>

// The C library functions, called through the PLT (see compile.sh)

void *malloc(size_t size);
void free(void *ptr);

void *alloc_free_alloc(size_t n, size_t m)
{
  void *p = malloc(n);
  free(p);
  return malloc(m);
}
