# Prepared declaration rows at installer dispatch

This [provisional plan](plan.json) retains the full 1,427-module
[scanner and row selection](../agua-prepared-source-rows-v1/README.md).
It adds the actual installation traversal and dispatch reads. There are
1,564 modules and 14,753 direct project imports. Compilation, coqdep
comparison and recursive checking remain open.

* [AguaLInstallRowReads](../../../../rocq/AguaLInstallRowReads.v) uses
  the closed write footprint of array 67. For an index inside the ordered
  fold, the statement retains the call, guard and dispatch, the two
  successful loads after reset, and the rest of the fold. The field
  addresses use the existing word-level tag and name equalities.
* [AguaLInstallSourceRows](../../../../rocq/AguaLInstallSourceRows.v)
  starts from SourceRows and Traversal. Its statement associates each
  index of the prepared list with a decoded physical row and a dispatch
  using the original tag and raw name. Every user declaration has
  at least one such index. Duplicate declarations are allowed.
  This leaves the interpretation of the scratch expressions, the
  selected action and resulting pending records open.

At plan generation 1,087 module entries had matching source and import
records and a compiler marker. In order, the verdict v9 origin adds
840, Main stop race v2 adds 24, reset guards v12 adds 220 and the
push/writer repair v4 adds three. No further matches were found in
the anonymous reader origin. The remaining 477 require compilation.
Reuse also depends on command, receipt and dependency object checks.

The scanner and installer are separate targets. Connecting the
parsed state to the same physical run requires the broader
[installation proof](../agua-elf-installation-v2/README.md).
`full_port_complete=false`.
