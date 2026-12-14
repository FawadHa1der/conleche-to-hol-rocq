# Isolated HOL finite-set registration review

The [bounded diagnostic](diagnostics.tar.gz) contains the generated ML,
the compiler and live HOL receipts, both command logs and the decoded
report. The audit checks 27 new definitions and constants, including
the implicit FINREC registration, three FINITE witnesses, seven closed
exports and eight parser infixes. It compares the old and new registries
and requires unchanged axioms, basic rewrites and type constructors.

The original isolated log passed the generated comparison. Independent
mutation tests showed that swapping both terms together between two
export rows could escape the standalone Python review. The [current
review](review.log) pins both sides to exact typed terms. The tests
construct the terms separately from the seven source statements.
[Eight tests passed](mutation-tests.log), including all 21 paired swaps,
individual term changes, and declaration and witness swaps. The
regenerated ML units, input plan and decoded JSON report matched the
original build. All command evidence and output hashes were checked.

```sh
python3 -B verification/cloud/hol_set_audit.py --execute
# To review the captured log, extract diagnostics.tar.gz in an empty directory.
export HOL_SET_AUDIT_LOG="$EXTRACTED/hol-set-audit-diagnostics/tmpyf6enj7q/evidence/20261214T203136-0c669e7af4694925ab792b150ff9d28e/command.log"
python3 -B verification/cloud/hol_set_audit.py --log "$HOL_SET_AUDIT_LOG"
python3 -B verification/cloud/test_hol_set_audit.py -v
```

This isolated process does not establish the registry transition after
the full knot prefix. The combined replay must bind the generated code,
the command receipts, the adjacent states and the actual theorem log.
No new mathematical component is accepted here.
`full_port_complete=false`.
