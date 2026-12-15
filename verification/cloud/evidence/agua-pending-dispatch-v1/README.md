# From a marked first result to the pending checker

Source plan only. The [provisional closure](plan.json) contains 1,578
modules and 20,341 imports. It retains all 1,333 modules of the [loaded
ELF driver](../agua-loaded-elf-driver-v4/README.md) with the same source
bytes and imports. The new target is AguaLELFPending. The ordinary
`agua` profile can compile the sources. Any complete recursive check
needs resources for the linked executable as well.

## Scope of the proposed proof

1. Control array 1 at word 130 holds the pending count. Start with the
   actual zero-filled ABI heap. Check each write to the array, including
   dynamic offsets and block copies. Check the body and recursive calls
   of every allowed function. The dispatch function and phase B are
   excluded from the phase A call graph. The special case is
   `pend_push`, which tests the old count against 2^62 before writing
   three words and incrementing the count.
2. In `check_a`, follow the real frontend result, pin installation,
   installation fold and `par_compact`. Preserve the exact declaration
   calls at every ascending index up to the limit read by the fold. Use
   the count bound to show that adding 2^63 cannot wrap to ACCEPT. Keep
   the early return of 1 for frontend rejection.
3. In `check_b`, the sequential memory layout provides an empty seed
   and an aliased header. The pending call takes the lower bound zero,
   the unmarked count and the third argument from header word 3.
   Successful return must preserve the actual heap from that call.
4. Transfer the two-way condition to RAX and RDX for the same run of
   the loaded image, retaining the decline branch, source errors and
   physical memory relation. The ABI space condition and all machine
   choices remain explicit.

The declaration limit still needs to be identified with the prepared
source list. The meaning and completeness of individual installation
and pending checks, fuel adequacy, and the higher-level checker and
runtime correspondences remain open. No compilation or kernel result
is claimed for the new sources. `full_port_complete=false`.
