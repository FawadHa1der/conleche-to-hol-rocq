# Parent guards and ordered worker inputs

This [provisional selection](draft.log) extends the seven roots of the
[completed compiler diagnostic](../agua-ordered-effects-v8/README.md)
with three new ones. The [delta](delta.json) includes all 3,927
previous module entries and 16 additional sources. It uses the same
shared base as the [first effects plan](../agua-ordered-effects-v1/README.md).
The [independent traversal](../agua-parent-arrays-v1/independent.log)
reproduced this source selection and the [comparison](comparison.log)
matched 54 bytes and both branch destinations. Compilation is pending.

* `X64DriverRomParent` sequences 12 further numeric ticks from the child
  return at `rom_name + 148`. The proposed 110-tick suffix from the
  lookup miss reaches `rom_name + 209`. The extra image and placement
  cover 54 bytes. The [byte comparison](compare.py) is prepared for
  the pinned PIE. The earlier decoding and service premises remain.
* `AguaLPendingExprOrdered` uses sort rows to cover the two remaining
  expression lookup sites at `quick_sort` and `proof_irrel_half`.
  Initial projection and sort readability remain explicit, as does
  readability of keys on calls exposing a new sort row.
* `AguaLPendingChildOrdered` uses the guarded row reads and the reverse
  fold over the level array to supply the interner child facts at
  both worker roots. It assumes readable slots of array 145 in the
  unread range on entry to the fold. It also retains the graph and
  table conditions and the new-key requirement above.

The [running kernel](../agua-effects-audit-v2/README.md) has no input
from this extension. `full_port_complete=false`.
