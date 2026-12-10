# Decoder integration follow-up

Reviewed materializer source:
`917a3aa73b133d580765bf58b9c7577ae9d7e403cb9e6849b9541cfc9b353bff`.
This is a narrow source-only composition review, not formal source clearance or
an actual boundary audit. No actual decoder or historical input bytes were read.

The follow-up found one definite production blocker. In preserved attempt04
source `5ef1e9e219b832c0e35794507642145f2f625174084e87e582fce2e0db411c94`,
`portable_decoder_job` first obtains the helper namespace as `h`, then shadows
it with a digest in `for p,h in pins.items()`. Its subsequent unchanged frozen
`validate_receipt(..., h)` therefore receives a string. The author renamed the
loop digest variable. The independent focused regression reproduces the exact
attempt04 body failing with `TypeError: string indices must be integers, not
'str'`, then runs the corrected body through the actual frozen receipt
validator successfully.

That regression uses real `Memory` authentication, the complete production
`portable_decoder_job` body, `runner_policy`, and the pinned outer receipt
validator and guard leader/timestamp predicates. All unavailable full historical
and actual-data providers are explicitly labeled routing fixtures. It does not
establish full-chain validity. The first four fixture attempts and their exact
returns remain preserved; those attempts exposed incomplete fictional fixture
data before the fifth attempt completed the focused regression.

The integrated source was checked for these relationships:

- `portable_source_reviews` binds the exact decoder worker/factory source
  clearances and authenticates the complete root source checked map.
- `portable_outer_pure` retains the pinned outer disposition/history/receipt
  predicates and pinned historical process-identity parsers. Its only external
  byte accessor is `Memory.read`; it does not select main, a process scanner,
  filesystem receipt collection, or dispatch.
- `portable_collection` authenticates the fixed outer command template,
  substitutes only the root disposition hash, and delegates all start/poll/
  terminal checking to the complete pinned post validator. Its schema adapter
  leaves every actual argument, result and output byte unchanged.
- `portable_runner_terminal` authenticates the complete transcript and binds
  its parsed attempt/status/failure to the single receipt. Physical attempt
  membership and filesystem identity remain actual-capture obligations.
- `portable_decoder_job` binds the exact outer source/recipe/disposition,
  replays the pinned operational history, links it to the selected producer,
  reconstructs the decoder recipe using the pinned factory, authenticates its
  full input map, and invokes the pinned worker terminal/expected-metadata
  validators before the decoder collection/receipt/report checks.
- The V6 full recipe/predecessor replay, full retained auditor bundle, V8 later
  history, complete receipt-parent control union and final V8 validator remain
  production calls. The new decoder path has no production routing spies.
- Template hash `1985739aa30e437279e2b4963a0fd07cbf6566ca039e520d15613000c5763cd6`
  and outer-peer hash
  `65f4897258e8c0ba5f29cb94cbed78af0fcc776ea12348f950f05d7f6940de56`
  are pinned in the integrated source.

The recorded author attempt04 counts are 65 memory/parts, 36 issuance, 51
reports and **36 outer components**. All recorded `all_passed=true`. These
component checks did not run the complete decoder composition, so they did
not catch the helper-variable shadow. Their result counts are not presented
as full-chain coverage.

The independent 27-case snapshot API suite was rerun successfully on the same
integrated source hash cited above. No additional blocking issue was identified
in this narrow composition review. A complete actual binding, physical
observations, complete actual history, fresh absence, independent final boundary
review and unchanged V8 guard/outer checks are still required. All actual
templates remain root-bound separately; this review issues no gate.

`source_review_clearance=false`, `actual_boundary_validated=false`,
`proof_acceptance=false`, and `full_port_complete=false`.
