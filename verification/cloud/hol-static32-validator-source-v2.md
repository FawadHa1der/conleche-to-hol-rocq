# Static32 completed-result auditor v2 candidate

The frozen v1 auditor `010a500d` is rejected. Its cached artifact hashes could
miss a persistent file change after the first command check. The original
candidate, tests, source reviews, and independent counterexample remain intact;
`hol-static32-validator-v1-rejection.json` links those historical records.

The separately named `review_hol_static32_v2.py` preserves the v1 mathematical,
recipe, predecessor, and raw resource checks. It adds an initial evidence
snapshot and a final fresh content, directory-inventory, and path-identity
recheck. The snapshot covers all inherited and new build controls, result and
ledger files, command receipts, requests, raw logs and memory observations,
every declared input/output/executable, toolchain bin/lib inventories, local
audit helpers, and nested source-contract provenance. Supplied lexical roots
and all path ancestors are retained before resolution, including external
source/provenance aliases.

The terminal guard compares each shared-cache digest with the original pinned
value and freshly hashes all collected files. It then verifies directory member
sets and canonical identities. A persistent late addition, deletion, retargeting
or byte change therefore fails. Report hashes come from this checked snapshot;
the CLI does not reread result or helper bytes afterward to establish new report
bindings. The v2 Python function returns four values: result, ledger, receipts,
and terminal snapshot bindings. The CLI flags remain unchanged.

These are finite observations, not an atomic filesystem snapshot. They do not
detect a concurrent writer that changes and restores bytes entirely between
checks, nor any later change after the final observations. No proof process or
proof lock is used by the auditor.

The preserved source-only harness passed 59 tests: 46 v2 auditor tests and the
13 frozen producer tests. It explicitly blocks native/proof process creation,
locking, and every read beneath `/workspace/.proof-native`. New isolated tests
reproduce the original cached source/object/executable problem and require the
terminal guard to reject it; they also alter raw controls, results, ledgers,
helpers, inventories, external aliases and root/ancestor symlinks. A synthetic
snapshot collector test checks inherited/new control and external artifact
coverage without any actual run evidence.

Independent source review is still required. No actual static32 execution or
acceptance is claimed. A future successful replay and audit would establish
only the reconstructed mathematical prefix of 242 units and its 137 selected
static exports; all general integration and final port audit obligations remain
open, with `full_port_complete=false`.
