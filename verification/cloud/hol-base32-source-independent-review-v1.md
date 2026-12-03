# Conditional base32 source review

Independent reviewer: `/root/worker_wait`.

The candidate is cleared for a controlled fresh run **only after actual
checker5 evidence passes its complete validator**. This is source and synthetic
test clearance, not an executed HOL result. No compiler, HOL runtime, or other
proof tool was launched by this reviewer. `full_port_complete=false` remains
required, and no registry-446, stage2 or native-correspondence claim is made.

Reviewed identities:

| File | SHA256 |
| --- | --- |
| `rebuild_hol_base32.py` | `c90dfad5f80716df0a95140992f287275b41f7ad2739e294bc74e680748d0ad9` |
| `review_hol_checker5.py` | `f632599b9dc9cfcc6cc4d924caa331b1a89027a912ccf5b64e6b07094930405e` |
| `base32_prestate.ml` | `d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f` |
| `base32_ledger.ml` | `2072cbff6a45c8db49f29fc5ec2e937e459346c3f1d936c4569f7c7a594d6906` |

No blocking source issue was found. All 32 source hashes equal the immutable
base774 catalog's `load_order[22:54]`. Each compile command's ordered opens
matches the recovered historical namespace manifest: `Hol_loader`, `Hol_fast`,
`Con_leche`, then exactly the preceding frontend units. The original base32
export auditor is copied unchanged, including its 32 module/export-array
bindings. The expected ledger has 440 unique qualified names covering exactly
those units; runtime acceptance requires their exact order and encoded terms.

The 38-command recipe was checked independently, including its object order.
The new executable replays core/foundation/checker5 before `base32_prestate`,
then loads the exact 32 new units, the original 440-export auditor, and the new
state ledger. Thus the saved prestate is taken after the predecessor's audit
in the same process. The parsed embedded checker5 ledger must equal the actual
validated predecessor ledger, including its embedded foundation ledger.

The ML and Python checks retain the exact ordered old axiom and rewrite lists
and the old definition tail, with the new definition count measured at runtime.
Old type/constant registrations must remain unchanged; registry rows reject
duplicates and malformed indices. Every export requires empty hypotheses and
free variables, with exact expected conclusion encoding. The original auditor
also checks the three fixed source axioms. Audit helpers construct no new
axiom, definition or proof oracle.

The checker5 receipt validator reconstructs the actual core/foundation chain,
five source identities, expected export contract, staged source copies and
initial inventory. It compares all ten command labels, argv arrays, working
directories and outputs with the recipe; verifies each request, receipt,
evidence log, executable and artifact hash; and requires the complete growing
source/library/prior-object input chain. It reparses the actual 40-export
runtime ledger and checks its same-process foundation state against the
validated predecessor. Status alone cannot satisfy the gate.

The base32 driver calls that validator before creating its build directory.
Independent synthetic checks verified refusal before staging or launching for
both a missing checker directory and an explicitly rejected checker result.
Seven additional receipt-boundary tests reject incomplete status, inflated
acceptance flags and incorrect parent/prefix links. The reviewer also ran all
43 discovered `test_hol_*.py` unit tests successfully, including the new eight
base32 tests. These nine extra gate checks and 43 unit tests are synthetic;
they establish no mathematical proof result.

The conditional plan's 38 argv arrays exactly match the generated recipe. The
full inherited input map plus new driver/validator/source/auditor pins protects
the new command chain, with outputs added after each guarded command. Fresh
actual checker5 acceptance, then base32 compilation/replay and independent
receipt review, remain necessary. No actual checker5 or base32 receipt was
invented or accepted by this review.

Evidence:

- `evidence/hol-independent-review/audit-base32-source-v1.py`
- `evidence/hol-independent-review/base32-source-review-v1.json`
- `evidence/hol-independent-review/base32-synthetic-tests-v1.log`

All reviewed candidates, approved predecessors and historical evidence were
left unchanged. The only writes were this review and its separately named
independent script, synthetic-test log and report.
