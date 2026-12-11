# Fixed historical representation summary contract

This held source component authenticates exactly provider09's policy-v4 bytes
and checks provider09's completed summary data shape. It does not read payloads,
call a provider, create an owner, issue acceptance, or establish that the provider
ran. The fixed provider SHA is source-review context, not runtime observation.

`validate_summary(summary, *, policy_raw, phase_mode, physical_pins,
physical_sizes)` accepts only `prepare-only`, `prepare+validate`, or `guard-only`.
The caller supplies its exact authenticated map and per-path sizes. Buffer-owning
callers derive sizes with `len`; metadata-only post callers derive both maps from
the already authenticated complete inventory. There is no census-only public
entrypoint or automatic fallback. The complete physical base must be present,
both logical whole paths absent, and all original leaf/count limits retained.
The caller remains responsible for authenticating bytes and census, physical
identity rules, and establishing the provider source and execution provenance.

`compare_preparation_summaries(original, expanded, *, policy_raw,
original_physical_pins, original_physical_sizes, expanded_physical_pins,
expanded_physical_sizes)` validates each summary as `prepare-only` against its
own complete physical map and computed count/total. Every original path/hash/size
must remain in the expansion. Only after both accounting records pass does it
compare every non-accounting logical witness exactly. It does not drop either
summary from preparation equality or exempt arbitrary fields from comparison.

Both APIs return `True` only for contract consistency and raise `ValueError` on
refusal. Private policy-parameterized helpers exist for small fictional source
fixtures only; operational integrations must call the public fixed-policy API.

Every phase requires all seven G7 maps, including two empty represented maps,
both whole references, and the exact fixed-post canonical result digest.
MAT20 whole-map coverage is required only in `materializer.prepare`; helper992
whole-map coverage is required in each phase. Expected witness map contents are
projected from the authenticated fixed policy and canonical sorted JSON pairs.
Dictionary insertion order is not an evidence identity; list order and all
primitive types are exact. Booleans never substitute for integers.

The closed integration schedule is: one fixed-post export and one
`finish_phase -> summary` export per phase, and exactly one accounting export
inside that summary. Counts are therefore 2/1, 4/2, and 2/1 for the three modes.
Additional public provider `summary()` or `accounting()` observations are allowed
by the provider API but deliberately rejected by this narrower integration
contract. Identity recheck exports are separate and absent from summary schema;
no new identity counter is invented.

Completed accounting requires zero work/derived charges, no active operation,
scope or phase, unpoisoned state, exact sorted completed phases, and charge
`P + 16,777,216`. The unchanged nominal replay inequality is
`P + 16,777,216 + 50,331,648 + 132,759,064 <= 2,147,483,648`, so
`P <= 1,947,615,720`. This is raw/provider accounting, not a bound on total Python
heap or sampled process-group RSS. Serialization transients and other callers'
buffers retain their independent phase-budget obligations.

All summaries/physical facts in the tests are tiny private fictional fixtures.
The real source and policy are read only as bounded source/metadata. There is no
actual payload verification, proof, origin credit, current-absence claim, runtime
admission, or full-port completion. The first test attempt failed in a mutation
helper because a dictionary literal evaluated incompatible conversions eagerly;
its source and exact return are retained. The corrected harness uses explicit
type branches; the operational component did not change for that correction.

This packet introduces no operational source placements or new runtime layer.
Root integration and independent exact-source clearance remain required.
