# Independent review of remaining100 candidate v1

The source/ownership/recipe review is satisfactory, but **the v1 candidate is
blocked from launch** by two raw-evidence validation defects. Keep the frozen
v1 producer, auditor, helpers, plan and counterexamples unchanged; correct
these defects in a separately reviewed version.

Reviewed delivery: `2d3d79ad61b029b62714bccea23a1bf5ab7414b56d004650942a079def12a185`.
Reviewed freeze: `cba7c3ea5c1f324d90f8fd4d82fbde5ae92183bab6d36d37dd6b461713bdf086`.
Producer: `64c8a713…`; auditor: `82a64081…`; evidence helper: `5e44181c…`;
snapshot: `a885a91c…`; plan: `5d520631…`.

## Blocking findings

1. `hol_remaining100_evidence_v1.verify_command` compares the runner schema and
   successful exit with ordinary Python equality. It accepts `schema=true`,
   `schema=1.0`, `exit_code=false` and `exit_code=0.0`. These are not the literal
   integer schema and exit fields emitted by the pinned runner. The independent
   fixtures preserve their request/receipt/hash relationships, and the real
   verifier plus terminal observer still accepts them. A full fictional
   completed-auditor fixture also reports its success status with a boolean
   exit in the first command receipt. Require primitive integer schema 1 and
   exit 0; review all new raw runner fields for corresponding bool/number
   substitution. Existing numeric resource and false-scope tests already
   reject the tested boolean child-RSS and integer-zero proof flag.
2. `Snapshot.json` and the raw sample parser use permissive `json.loads`.
   Duplicate schema keys in an immutable request, duplicate exit keys in a
   receipt, duplicate elapsed keys in samples, and duplicate available-memory
   keys in admission/final-memory records are silently resolved to the final
   value. All five malformed raw-file cases pass after their hashes are
   consistently updated. The full fictional completed auditor also accepts a
   request containing `schema:999` followed by the valid duplicate field.
   Use one strict duplicate-key/nonfinite-rejecting JSON decoder for metadata
   and every sample line. Do not weaken immutable historical anchors or repair
   any historical raw record.

The first guarded suite ran all 46 author tests plus 18 independent attacks:
64 tests, six expected-rejection failures, zero errors. A second isolated
batch reproduced three additional duplicate-key cases and two full-pipeline
acceptances. The accepted counterexamples are fictional files only; none is
proof evidence or an actual runtime result. Source/predecessor/recipe trust
callbacks in full-pipeline fixtures are explicitly synthetic; actual receipt,
resource, theorem-log and terminal-observer code executes.

## Corroborated source and contract properties

- Independently rederived all 100 exact source owners and 516 printed
  name/conclusion bindings from the seven historical exporters and original
  theorem arrays. Cohorts are 32/134, 32/166, 32/171, 1/21, 1/11, 1/3 and
  1/10. The last ten printed names remain unqualified. All three ML controls
  were read and match their pinned source identities.
- Read the complete 7,198 lines of the 100 source files for ownership and a
  broader unsafe-admission/side-effect name scan. No scan finding occurred.
  Recognized top-level construction uses `prove`, kernel definition/type
  mechanisms, two local tactics and one `BETA_RULE`; no scanned admission,
  unsafe object/marshalling/dynamic-loading, file/process side-effect or audit
  output spoofing primitive was found. This is scoped source evidence, not a
  theorem about arbitrary OCaml code.
- Rehashed 178 repository source/control pins. The accepted242 chain is rooted
  in the exact milestone, strict completed report and independent review;
  original static32 result/ledger hashes are retained references, not reopened
  live artifacts. Every historical `CLOUD_`/`[NATIVE ` line must replay with the
  same digest/count. The new Python term decoder independently checks type
  arities, constant instances, closed516 exports, ordered old axioms/rewrites,
  definition tail and registry preservation. Runtime definition count remains
  observed, not predicted.
- Reconstructed the exact 106-command recipe. There are 103 fresh compiles,
  one link, one object-information command and one replay; all use the exact
  `env -i` map. Every old linked object/auditor precedes the new prestate and
  103-object suffix. The 100 mathematical units never reuse old CMI/CMO files.
  The configured compiler/preprocessor/shell/interpreter identities remain
  pinned to the six frozen observations; current binaries and their operating
  system loaders/libraries were not read or attested by this review.
- The proposed caps remain 1 GiB RSS and 7 GiB reserve, 90 seconds for each
  compile/link, 30 seconds for object information, and 1,200 seconds for replay.
  There is no automatic retry or policy relaxation. Root authorization and
  actual live admission remain required.
- The completed auditor and its pure import closure do not import a producer,
  subprocess module or runner. Its exact recipe, growing input chain,
  source/object staging, output map and inherited include/toolchain membership
  are checked before one retained final observer.
- Independent late content change, alias retarget and unknown-prefix-file
  insertion at the final identity-pass callback were rejected by the corrected
  snapshot. Dangling aliases were refused before byte-open. Exact-argv,
  unrelated-input-map, changed old audit-line digest, wrong definition delta,
  inconsistent polymorphic constant instance and duplicate registry attacks
  were rejected. The earlier95bde draft and its rejection remain preserved.

## Scope and next gate

No compiler, HOL replay, native job, proof lock or live proof-generation/prefix
read was performed. The six interpreter observations were consumed as frozen
metadata. All v1 sources and author evidence rehash unchanged after the tests.

The separate correction needs independent source review and the same successful
fixture corpus plus all preserved counterexamples rejected. Only then may root
consider an actual serial launch and the proposed resource policy. The later
actual completed audit and root acceptance remain separate gates. Prospective
mathematical prefix342 is conditional; historical registry446, stage2,
cross-system correspondence and full-port completion are not accepted.
