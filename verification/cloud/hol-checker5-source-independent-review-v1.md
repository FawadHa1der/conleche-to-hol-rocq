# Checker5 fresh replay: independent source review

The candidate is approved for controlled fresh execution under the coordinator's
serial compiler slot. This is source review, not an actual checker replay result.
The independent reviewer launched no compiler or HOL process. All 44 synthetic
HOL tests passed, including nine new checker acceptance tests.

Reviewed source identities:

| File | SHA256 |
| --- | --- |
| `rebuild_hol_checker5.py` | `12fe991550fe46a13d37b95a5f4e057d12d2f52370393f32fbd001c307e8ac80` |
| `checker5_ledger.ml` | `f79c5550b41bb932e2880e9b9cf9761b391a3bd461d1313568563adecb82c110` |
| `checker5_prestate.ml` | `d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f` |
| `review_hol_foundation.py` | `14471ea865a0327c125fa090068ebae1d564d9312de6daa68595b52a1dc78ad4` |

The five project sources are exactly `Nat_install`, `Zero_install`, `Eq_install`,
`Quot_install`, and `Con_leche`, with hashes and order from the pinned historical
catalog. The first four retain cumulative foundation namespace opens;
`Con_leche` uses its historical core-only opens. The ledger uses the pinned HOL
preprocessor for qualified uppercase theorem values.

The ten-command recipe preserves the fresh core and foundation object chain.
In the new process, the foundation state audit runs before the checker snapshot;
the five project units then run before the checker auditor. This order permits
checking the actual state extension rather than assuming an endpoint or loading
an old process snapshot. The old forty export bindings are preserved exactly
after the explanatory comment.

Before staging, the driver reconstructs and verifies the actual foundation's
source, toolchain, object and receipt chain. Each new guarded command carries
the full inherited inventory plus the new driver, verifier, exact sources and
expected-ledger pins. Fresh directories and immutable per-attempt evidence are
required; all existing resource and serial-job safeguards remain in force.

The parser requires the embedded same-process foundation audit to match the
previous actual ledger. It then requires exact names, order and encoded
conclusions for all 40 checker exports, with empty hypotheses and no free term
variables. Ordered prior axioms and rewrites, the old definition tail, and prior
type/constant registrations must remain intact. New definition counts are
measured. The audit helpers introduce no axiom, definition or proof oracle.

Synthetic checks reject changed exports, open hypotheses/free variables, changed
prior definitions/axioms/rewrites, changed constant types/type registrations,
missing state, wrong deltas, runtime failure markers, and missing, repeated,
misordered or nonfinal completion markers.

Actual compilation, runtime kernel evidence and a subsequent independent result
audit remain required. Even a successful checker5 replay would not establish
historical registry-446 identity, stage2, native correspondence or full-port
completion. `full_port_complete=false` remains required.

The exact proposed recipe, source pins and review boundary are recorded in
`evidence/hol-independent-review/checker5-source-review-v1.json`; the read-only
check is `audit-checker5-source-v1.py` in the same directory.
