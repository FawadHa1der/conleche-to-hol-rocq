# Fresh HOL core v3: independent review

The actual Linux core bootstrap passed the independent read-only review. Its
nine serial child receipts all record exit 0. The final `ocamlrun kernel.byte`
execution took 10.591 seconds with sampled peak process-group RSS 25,509,888
bytes. This establishes the fresh core bootstrap and its fixed source-axiom
auditor, not project-baseline, registry-446, stage2, native correspondence, or
full-port acceptance. `full_port_complete=false` remains required.

The review checked 44 exact source files, all 2,610 final input/output inventory
entries, the full growing command-input chain, source/object/executable linkage,
raw evidence hashes, and 189 resource samples. Commands did not overlap; recorded
resource bounds held and OOM counters did not increase. The executed bootstrap
driver SHA256 is
`ccc8842406272d72c4252ba8d6c8e3935c8c584321fd9ccfad49d1bf4cb4c9ee`.

The actual ledger contains 3 axioms, 112 definitions, 34 rewrites and one
reflexivity witness. A separate parser translated all 150 terms into the frozen
independent decoder's syntax; every application is well typed, every conclusion
has boolean type, every constant occurrence is a valid instance of its registered
type, and recomputed free-variable counts agree. The 11 type and 130 constant
registries have unique names. The witness is exactly equality of the closed
boolean identity abstraction with itself. The 32 rewrites with free term
variables are recorded honestly; all recorded theorem hypotheses are empty.

The reviewed source-defined axiom auditor checks the three standard source
axioms (eta, choice, infinity), closed hypotheses, and a closed reflexivity
rewrite. These are HOL's declared logical assumptions, not an empty Rocq-style
axiom report. No project export was substituted for that core witness.

The failed v2 attempt remains intact. Its first five compilations passed and
sixth compilation failed on uppercase `REFL` without HOL preprocessing; no link
or HOL runtime ran in v2. The exact v2-to-v3 change is one preprocessing flag
for the ledger, using the existing pinned Camlp5/`pa_j` command. Source, auditor,
limits and proof gates did not change. All six v2 receipt and evidence hashes
were independently rechecked. The malformed duplicate installed-header guard
was also reviewed, and all 35 HOL synthetic tests passed.

Separate source-only checks exactly regenerated the 2,371-export historical
catalog across 342 units and 16 cohorts. Historical ledger pins match the task's
starting Git commit. Its expected statements have exact conclusion hashes,
complete structural decoding, well-typed applications, boolean conclusions and
no free term variables; this is neither derivability nor fresh kernel evidence.
The cohort listing is not a runtime load order.

New machine-readable review records, all created without running proof tools:

- `evidence/hol-independent-review/core-v3-independent-review-v1.json`
- `evidence/hol-independent-review/core-recipe-followup-review-v1.json`
- `evidence/hol-independent-review/baseline-exports-review-v1.json`

Their reproducible read-only checks are in `audit-core-v3-v1.py` and
`audit-followup-v1.py` in the same evidence directory. Historical raw logs,
receipts, reports and decoder files were not edited.
