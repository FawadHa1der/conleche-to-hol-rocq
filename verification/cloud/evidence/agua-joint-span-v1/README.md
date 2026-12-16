# Prepare the reader interval and derive memo effects jointly

The [19-root compiler selection](selection.log) adds 19 modules to
the [sort-key plan](../agua-worker-sort-keys-v1/README.md). The
[shared source traversal](prefixes.py) reproduced all six [plans
and pin lists](independent.log). The shared delta uses the same
base and intermediate plan as the earlier attempts. The CLI round
trip and [seven tests](plan-tests.log) passed.

* The [byte comparison](compare.py) matched [133 bytes](comparison.log)
  starting at `rom_name + 279`, 28 instruction widths and seven
  branch targets. The proposed path skips two jumps. It would extend
  the previous 124 ticks by 26 to `rom_name + 412`. The reusable
  block and frame lemmas carry the image, placement, physical stack
  and previous reader premises through the driver composition.
* `AguaLPendingMemoSortValues` isolates the stored argument of
  `ilpl_put` given the actual substitution call result. The
  separate joint induction in `AguaLPendingJointFlow` aims to
  derive the result, growth and cache preservation together using
  smaller fuel. Its caller `AguaLPendingJointOrdered.both`
  requires the initial memo invariant and readable `lv_intern`
  parameters in both workers.
* `AguaLPendingParamOrdered.both` is a separate reduction of
  `lv_intern` using the parameter rows, temporary reads in array
  192 and names passed by `slp_go`. This version retains the
  cache entry condition. The two reductions still need to be joined.

The compiler and recursive checks are pending for all 68 sources
added to the 3,927-module compiler origin. These proofs remain
conditional on a ready visit, ordered execution and initial heap
invariants. `full_port_complete=false`.
