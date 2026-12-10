# Independent source review of the paired actual F8 theorem

The frozen candidate passes this source review with no blocking finding. The
review covers all 409 lines, eight proof scripts, the complete 879-module source
map, and 36 exact supporting declaration/proof spans. This is a fresh review
after the interrupted peer turn. It does not promote unfinished work from that
turn to a completed check. The new evidence directory is exclusive, and no
earlier candidate, map, review or evidence file was changed.

The exact `PNOuterCorrect` and `PNArmCorrect` predicates quantify the program,
growth statement, typed store, rank, memo, handle, source-word fuel and actual
input/output state inside the interpreter-fuel parameter. The only premises are
the exact `PNCode`, initial `PNContext`, initial `NLive`, and successful actual
invocation. The initial context has its eight reviewed fields, including both
physical memo representation and semantic memo soundness. The code record keeps
the 21 exact lookups and two word-base equations. No final store, frame, recursive
endpoint, callback, capacity or sufficient-fuel premise is introduced.

The paired induction generalizes those inputs before induction on interpreter
fuel. F7's literal-call decompositions exclude successful interpreter fuel zero.
At a successor, the actual nested calls have the smaller interpreter fuel. The
outer decomposition separately derives the source-word nonzero guard and exact
natural predecessor; its guard occurs before both shortcuts. The outer call
alone decrements the source word. String and number arm children receive the
unchanged arm source word, and the anonymous arm makes no recursive call.

The persistent shortcut uses the physical tier/read correspondence and returns
the original heap, store and memo. For a first memo hit, `pn_find_actual` derives
the actual probe shape, current slot, represented memo entry and encoded value.
The successful value expression is a checked heap read, identified with that
same slot. The reconstructed checked-computation equation is then passed to the
unchanged F6 theorem; its memo-hit branch consumes initial semantic memo soundness
to establish live persistent output and equal meaning. Physical representation
alone is never treated as semantic memo adequacy.

For a first miss, the actual smaller-fuel arm call supplies its result and full
postcondition by induction. The second probe executes on that actual post-arm
heap after the real assignment to local 5. B3 recovers the current-memory
`memoFindModel` equation from the actual probe and transports it across the
assignment to locals 2, 3 and 4 before applying the actual put theorem. The
composition supports both hit and miss, including the actual growth branch; it
does not reuse the first probe's slot or assume another miss. The final logical
memo binds the original key to the actual arm result, with the derived write
frame preserving stores, slices, pool, pool bytes and the raw scratch flag.

The arm's constructor branch and ready-state heap/locals come from actual F7
reads and the initial live typed representation. Anonymous interning uses B4's
actual call result. For a string node, the saved offset/length and payload query
are derived before recursion. Initial WF supplies parent liveness. The smaller
actual child theorem supplies its successor context, persistent result, singleton
encoded return and `PoolSlKeep`. The query is transported from the real saved
heap to the real child heap using that derived keep fact and the initial pool
invariant. Local assignment preserves the heap. The actual interner then uses
those original saved offset/length values and the derived encoded parent.
No post-recursion reread or assumed child frame replaces that argument.

The number branch similarly obtains the actual saved word and
`Z.to_nat (U num) = number` from the initial represented view and number-fit
invariant. Rewriting `numberQuery` by this exact round trip preserves the natural
payload. B4 constructs the physical and checked interner result from each real
call. Child/interner pool and raw-flag frames compose, while the reconstructed
arm computation invokes B2/F6 semantic success. This yields the full approved
nine-field actual post, including typed extension, successor WF, semantic memo
soundness, live persistent result, denotation equality and original caller locals.
It does not demand eleven-clause WF of an off-image temporary cleared store.

The seven corollaries project the two actual theorems, specialize each to a
physically represented empty memo, derive two equal-`Some name` denotation
statements, and specialize actual anonymous arm success to source word zero.
The empty-memo cases prove semantic emptiness but retain physical empty-memo
representation as an initial premise; they do not assert that a reset ran.
The denotation cases derive an initial successful observation from rank and
liveness, so the result is not equality of two failed observations. Anonymous
zero success remains conditional on an actual successful call; neither that
case nor the paired theorem asserts totality or sufficient capacity.

The independent finite checker rehashes 904 repository inputs and rechecks them
after analysis. It reconstructs 879 source hashes/import lists, 8,805 dependency
edges, the full 44-target reachable closure and a valid unique topological order.
All 877 previous rows, order and targets are unchanged, with only the two new
modules appended. `PersistentOps` remains pinned to `7c53986f…`. Four original
generated-source path labels are resolved only through the retained repository
snapshots. The source map is still provisional until authoritative `coqdep`.

All eight scripts end with `Qed` and have the exact corresponding
`Print Assumptions` declarations. No forbidden admission, axiom, parameter,
abort or functional-extensionality token appears in the new code outside
comments and strings. This is lexical evidence, not an executed assumption
audit. Three positive and 28 negative fixtures test supported directive parsing,
nested comments/quoted strings, delimiter failures, forbidden tokens, missing
or duplicate graph rows/imports/targets, backward edges, source-pin mismatch,
old-target preservation and acceptance-flag refusal. The successful exact tool
collection is retained. These tests ran with actual proof/native/process/lock,
archive and external-path accesses blocked; no prohibited access was attempted.

The checker is not a Rocq parser, elaborator or kernel, and source inspection
does not certify tactic execution. Fresh compilation, actual dependency checks,
recursive kernel/assumption audit and final correspondence audit remain required.
The result is name-component successful-run partial correctness under the stated
initial/code premises. Error/AM identity, loaded-program lookup realization,
reset/dropScratch, other memo tables, twelve-clause freshness, four-store/F9
lifting, ABI/native execution and whole-port completion remain open.
`execution_authorization=false`, `proof_acceptance=false`, and
`full_port_complete=false`.
