# Focused test of the row 115 observer

The [diagnostic](focus.py) reuses the exact first 31 objects through
checker5_ledger from the row 110 link command. It runs their initializers
again, then stages the original error and state types, pure and throw
definitions, and the single recursive declaration. It snapshots both
sides of that declaration and requires the actual defining predicate
to match the clausewise closure. It cannot grant component acceptance.

[The source check](source-check.log) counted 32 arguments ending in
`.cmo`. That included the Camlp5 preprocessor command. The
[corrected count](checked-schedule.log) distinguishes its parser
plugin from the 31 actual link inputs.

The [digests](files.sha256) include the compressed original v6
extension driver to reproduce the earlier failure review. Run from
the repository root with the recorded Linux paths.

`full_port_complete=false`.

## Focused replay passed

The [execution](siteA.log) compiled and linked 280 inputs, then ran
with 289 inputs in 58.181 seconds. The [reconstruction](siteA-check.log)
verified both command receipts and reproduced the open and closed
theorem checks. Exactly one constant and one definition were added
between the two snapshots. The [archive](siteA.tar.gz) was compared
to the working tree and [hashed](siteA.tar.gz.sha256). The reviewed
prefix still requires the full integrated run.
