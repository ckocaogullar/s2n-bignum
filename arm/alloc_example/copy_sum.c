// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ***************************************************************************
// A client of malloc and free for the allocator contracts (see README.md).
// It copies the n bytes at in to a buffer from malloc, adds them up there
// and frees the buffer. It returns the sum modulo 2^64, or -1 if malloc
// returns NULL, in which case it does not call free.
// ***************************************************************************

#include <stddef.h>
#include <stdint.h>

// The C library functions, called through the PLT (see compile.sh)

void *malloc(size_t size);
void free(void *ptr);

int64_t copy_sum(const uint8_t *in, size_t n)
{
  uint8_t *buf = malloc(n);
  if (buf == NULL)
    return -1;
  for (size_t i = 0; i < n; i++)
    buf[i] = in[i];
  uint64_t sum = 0;
  for (size_t i = 0; i < n; i++)
    sum += buf[i];
  free(buf);
  return (int64_t)sum;
}
