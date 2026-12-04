# F7 literal finite name-promotion control decomposition

This new source increment follows the frozen recursive-name design and F6 root
source authorization `name-promotion-recursion-f6-root-source-review-v1.json`,
SHA256 `1523d8c9b508257f5826b34bbed67dea5784eb8386529dab1fd3dea2f37f6ae7`.
It is source-only. F8 simultaneous semantic induction and F9 initialization or
four-store lifts are not authorized or implemented here.

Five new modules contain 653 lines and 23 proposed proof scripts:

- `AguaLArenaNamePromotionControl` names the complete literal Fn1347 and
  Fn1307 control trees, including every guard, load, assignment, call and
  return. Two definitional equalities bind the complete declarations, with
  exact parameter/local counts. `PNCall` retains an actual finite invocation,
  its raw returned word list, caller-local restoration and the exact `setLocs`
  update. Its saved-local lemmas use the real destination list. A separate
  word-arithmetic lemma derives nonwrapping `f-1` and the unsigned natural
  predecessor equation from the actual nonzero test.
- `AguaLArenaNamePromotionPutTrace` derives both Fn1311 entry branches from a
  successful actual `pn_put` invocation and its exact lookup. The zero-found
  branch exposes the actual fresh-block execution and its signal; the nonzero
  branch skips that block and executes the literal value-write tail. The
  conservative signal decomposition records any actual non-Normal exit as
  such, without assuming the fresh/growth block is normal or semantically
  correct. The existing F4 literal bridge supplies the full fresh-body identity.
- `AguaLArenaNamePromotionOuterTrace` derives the persistent return, memo-hit
  load, or full miss path from the actual Fn1347 invocation. Fuel zero fails
  before the tier test. On a miss, the trace contains the arm call, a new
  second find in its successor state, and a put using that second result's
  found flag and slot. The main theorem has only exact `promote_n`/`pn_put`
  lookups and the outer successful call as premises. It derives the actual
  put route, source-word predecessor relation, returned singleton and caller
  locals. A separate theorem rejects source fuel zero without needing a put
  lookup, including for persistent inputs.
- `AguaLArenaNamePromotionArmTrace` derives the three successful Fn1307 paths.
  It retains checked tag/tier/index expression evaluations, width and closed
  scratch guards, actual tag tests and the selected count guard. The string
  and numeric fields are read before the child call. The same source word
  fuel in local0 is passed to that child, with no second decrement. Anonymous
  calls only `pi_nanon`. Child calls, constructor calls and raw return values
  are conclusions of the successful outer arm execution.
- `AguaLArenaNamePromotionSavedCalls` derives canonical call argument lists
  from those traces. The child result assigned to local5 is the actual head
  of its returned list, with the interpreter's real default-zero behavior;
  no singleton return arity is assumed. The saved offset/length or natural
  payload word survives the child invocation because invoke restores caller
  locals and only local5 is assigned. The put receives the original handle,
  arm result and the second probe's actual found/slot words. The put's return
  is assigned only to local6, so the outer return remains the arm result in
  local5. An anonymous specialization explicitly permits zero remaining
  source fuel under a successful anonymous execution.

Interpreter fuel is a natural number bounding `exec`. Both public outer
decompositions expose it as `S rest`; every immediately nested invocation uses
`exec p rest`. The separate source argument is a machine word. Only Fn1347
subtracts one from that word, after its zero guard; Fn1307 passes its own word
unchanged to the child. No equality or sufficient bound connecting the two
fuels is asserted. Source fuel zero is not interpreter fuel zero.

The predicates are transparent concrete execution records. They contain no
typed recursive-success callback, supplied child denotation/liveness, guessed
post-store, final WF, memo soundness, physical frame or allocation-success
premise. Trace helper theorems consume previously derived paths; the public
entry theorems construct those paths from the literal outer invocation. Raw
return lists are necessary because this interpreter does not enforce return
arity. F8 may derive semantic singleton results using its own simultaneous
induction and the established callee contracts.

The pure source audit expands the complete named declarations and compares
them with pinned generated Fn1347/Fn1307 ASTs. It records every call,
assignment, guard, stop and return context; enumerates the three syntactic
successful paths of each body; verifies the single source-fuel decrement,
two unchanged-fuel parent calls, pre-call payload loads, second probe and
put arguments; and checks Fn1311's exact fresh test, hit skip and common value
tail. The full original declaration texts/hashes and pinned ConAgua source
passages are retained. This is syntactic source evidence, not Rocq parsing,
elaboration, guardedness/tactic execution or formal source correspondence.

The initial unclosed delimiter in the unfrozen Control draft was caught by a
pure source check and corrected before freezing. That exact draft and the
observation remain under `evidence/name-promotion-control-f7-development-v1`.
The first preparation attempt also caught a missing finite-path resolver for
generated `AguaCheckerSourcePart042`: that file was already pinned by F6 root
review, but was absent from its compilation closure. Its exact draft script
and failure observation are preserved. Neither development observation is a
proof-tool failure.

The successor source map preserves the complete existing 865 rows, order,
targets and hashes, including both previously approved baseline repairs.
It adds the five new modules and that exact generated prerequisite, yielding
871 modules. The new prerequisite's dependencies were already in the base.
Every earlier 694/696/739/751/855/861/865 map and statement remains unchanged.
The freeze records the new declarations and all transparent definitions,
their exact assumption-audit targets, finite source closure and before/after
control hashes. No old source or actual launch plan is rewritten.

Independent source review and all actual dependency, compilation, kernel and
assumption checks remain pending. No typed/physical recursive correctness,
pool-slice or scratch-byte preservation, memo update semantics, empty-memo
initialization, clear/reset, totality/capacity guarantee, exact AM/error
identity, native/HOL/x64/ABI/ISA result, or final audit is claimed. No live
build/object/tool-prefix or process read, proof command, lock, archive, child
delegation or commit occurred. Only finite pinned `.v`/upstream source and
source-control records were read. `ready=false`, `execution_authorization=false`,
`proof_acceptance=false` and `full_port_complete=false` remain in force.
