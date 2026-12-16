# Read and save the parent name word

The [proposed compiler selection](selection.log) retains all 11 roots of
the [array draft](../agua-parent-arrays-v1/README.md) and adds
`X64DriverRomWord`. Expand the [delta](delta.json) as in the
[first worker diagnostic](../agua-ordered-effects-v1/README.md).
The [independent plan](independent.log) reproduces all four plans and
pin lists from one fresh traversal of the source graph. For each shorter
list of targets, [prefixes.py](prefixes.py) requires its recursive closure
to be exactly the corresponding prefix of the full visit order, then
checks the canonical plan and pin bytes against the saved delta. The
[CLI round trip and tests](plan-tests.log) also passed on the largest
plan. Run `python3 -B verification/cloud/evidence/agua-parent-word-v1/prefixes.py`
from the repository root at this revision.

The [byte check](compare.py) matches [70 bytes](comparison.log) and
14 instruction widths starting at `rom_name + 209` to the pinned
executable layout. Two signed 32-bit displacements point to the error
handler and a third points to the alternative tag path. This follows
the [12 parent instructions](../agua-parent-effects-v1/comparison.log).
The four new sources aim to derive the load of 2 at pin offset 2,
the two stores and the fall-through to `rom_name + 279` from the
matching pins. This would give 124 numeric instructions since the
lookup miss. Code placement and the loaded bytes of the added segment
are explicit, along with the previous decoder and service premises.

The 26 new modules are outside the 94-target kernel request. The
provisional check supplies no compiler or kernel result.
`full_port_complete=false`.
