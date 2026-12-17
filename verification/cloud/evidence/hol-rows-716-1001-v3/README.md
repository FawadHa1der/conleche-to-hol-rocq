# Check generated types in the row 1001 decoder observer

The [v2 run](../hol-rows-716-1001-v2/README.md) stopped at the first
predecessor membership theorem. Its checker allowed one generated
type name. The theorem has three independent type coordinates.

The [observer](../../hol_decoder_fresh.py) matches types at corresponding
variables and constants in the complete terms. It requires disjoint
sets of generated names, a total one-to-one correspondence and agreement
in both directions after substitution. The unchanged final checks still
require closed formulas, zero hypotheses and agreement up to bound
variable names. The log includes the original parsed formula and the
ordered mapping. Reconstruction checks the decoded types independently,
including the type of an open recursive head when applicable.

The [independent review](decoder_review.py) derives the map again from
the raw statements. It separately builds both membership propositions,
both subset propositions and both defining equations for the original
and fitted classes. It still checks all other registrations, exports,
events, abbreviations and inherited definitions.

The [driver](../../hol_knot_decoder_retry.py) calls the complete v2
preparation and changes only the observer in the staged files. It
binds the earlier driver, the new [monitor](../../hol_decoder_retry_exit.py)
and the new source hashes. The [comparison](compare.log) matches
19 preview fields. The previous plan and continuation hashes are
unchanged. The [34 regression tests](runner-tests.log) compare the
full event consumption, driver checks, source bytes, compile flags
and endpoint restrictions. The [initial independent suite](tests.log)
covered the basic class. The [expanded suite](fitted-tests.log) adds
the fitted class to those 19 tests. These checks run without a proof
process.

The planned replay covers the same 286 sources, 776 exports and 98
declarations in 284 commands. Rows 603, 604, 606 and 612 are still
deferred. Only a successful replay, reconstruction and independent
review may add component coverage.

`proof_acceptance=false`, `full_port_complete=false`.

## Runtime admission

The [prefix review](inspect-start.log) checked 281 compiler commands,
the link and the object inventory, including their ordered receipt
chain. The [request](request.gz) binds all 8,115 runtime inputs.
[Admission](admission.gz) succeeded at 13:12 UTC on 17 December 2026.
The [fixed prefix](driver-prefix.gz) records the driver output before
runtime completion. The final command and both reviews remain pending
at this checkpoint. No additional sources are credited here.

## Completed replay and independent review

After the launch checkpoint, [all 284 commands](inspect-run.log)
passed. The last command ran for 1,928.03 seconds. The driver result
SHA-256 is `6468eabf79dc25d1e1b5543dab689dce5bbf4feaf40f57b432cab49a39cdf3e1`.
[Reconstruction](checked-replay.json) reproduced the audit. The
[independent review](component-review.json) accepted 286 further
mathematical sources, 776 closed exports and 98 declarations, with
the three axioms and 34 rewrites preserved. No source changes were
required. The [archive comparison](verify-archive.log) matched 5,003
members, including the complete command logs.

This gives 1,338 of 1,758 mathematical sources and 1,453 registered
units. The contiguous prefix stays at 943 sources through row 602.
Rows 603, 604, 606 and 612 remain scheduled after 1128. Keep the
full predecessor chain for the [history replay](../hol-rows-1002-1128-v2/README.md).
This is a component result. `proof_acceptance=false` and `full_port_complete=false`.
