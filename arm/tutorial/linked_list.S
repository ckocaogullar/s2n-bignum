// length: return the number of nodes of the NULL-terminated list at x0
  mov x1, xzr
  cbz x0, done

loop:
  ldr x0, [x0, #8]
  add x1, x1, #1
  cbnz x0, loop

done:
  mov x0, x1
  ret

// push: link the node at x1 in front of the list whose head pointer is at x0
  ldr x2, [x0]
  str x2, [x1, #8]
  str x1, [x0]
  ret
