# F9 full-reset pool and slices — source candidate V1

This additive three-module source candidate composes the actual mathematical
zero-reset invocation with pool access, restored frontiers, `PoolOK`, and the
complete `NameStringSlices` predicate. No compiler, tactic elaborator, kernel,
generated extractor, original artifact or actual proof job was accessed. All
compiled/proof acceptance flags and `full_port_complete` remain false. The
seven execution, three local-law and two logical-slot modules are unchanged.

`AguaLArenaScratchResetPoolAccess.v` transports PT0 access backwards from the
literal successful zero top step, through successful tail execution and the
complete outer invocation. It uses the exact head memory/local frame, count
store execution theorem and phase length invariance. The earlier CTL62 access
result also gives CTL0 room. Neither access fact is added as an initial
invariant to the successful-call corollaries.

The same module proves that both old pool observations survive the head and
phase A. If `q` is the old top when its tier is zero and the old saved top
otherwise, the complete reset finishes with both top and saved top equal to
`q`. Both ordinary and SCB-wrap paths use the exact full nineteen-block head.
The pure memory theorem states the two access guards explicitly; the actual
successful-invocation theorem derives them from its execution equation.

`AguaLArenaScratchResetPoolResult.v` derives final `PoolOK` from initial `PoolOK`
and those frontiers. Array lengths, hence pool capacity, are unchanged. The
existing local-law theorem places `q` within the low pool and below 2^40; its
index is therefore `q` and its tier is zero. Persistent `RecordSliceLive`
survives because the initial persistent offset condition and existing lifetime
disjunction place the whole slice below `q`. No extra `CoreModeOK` or other
initial invariant is needed.

`AguaLArenaScratchResetSlices.v` proves the concrete scratch string count
CTL[37] becomes zero. CTL62 accessibility supplies that store's room; all
subsequent count stores write only zero, and the top step preserves CTL[37].
The final `NameStringSlices` result combines that vacuous scratch case with
the earlier persistent count/record-field frame and persistent slice theorem.
The final bundled statement takes only the exact literal lookup, initial
`PoolOK`, initial `NameStringSlices`, and a finite-fuel successful invocation.
It returns final `PoolOK`, final `NameStringSlices`, and both exact frontiers.
It does not infer `NameStores` or canonical denotation from these facts.

There is no new initial invariant, postcondition callback or strengthened
bridge. The finite PoolOK-only missing-PT0 counterexample remains in the frozen
local-laws packet; successful execution supplies the missing access. No old
scratch live slice, ordinary `PoolSlKeep`, scratch-key `MemoSound`, or
`PNContext` preservation is claimed. Raw record/pool byte preservation remains
the earlier concrete frame, distinct from lifetime preservation.

All three first drafts are preserved. PoolAccess was refined only to use the
same local reduction controls as the accepted tail proof and to rename a local
proof hypothesis from the command keyword `Parameter` to `ParameterZero`.
No compiler attempt occurred. The source seal rechecks the exact earlier
author packets/inputs and peer report identities, closes the new provisional
source import graph, rejects unfinished/assumption tokens, and records finite
pure fixtures. It is not Rocq parsing, tactic success or kernel acceptance.

The bounded fixtures replay the frozen earlier supplied models and add a
checked-list transcription of zero-reset reads and stores. They exercise both
SCB branches, low/high/empty/endpoint pool frontiers, preserved persistent
records, cleared scratch count, and each path's PT0 read or write check. Missing
PT0 and CTL62 fail at the expected checks. A missing unrelated slot header is
permitted in the ordinary transcript but fails when the wrap path reaches it.
Old scratch-slice and missing-persistent-offset counterexamples remain visible.
The fixtures do not implement or authenticate the actual finite-fuel interpreter
or generated checker and are not an actual execution receipt.

Full physical `NameStores` for the dropped graph, all final name counts/flag,
complete persistent table/key/hash/map preservation, twelve-clause NWF,
persistent canonical denotation, F8 promotion/reset composition, concrete
generated lookup, actual compilation and recursive independent kernel audits
remain open. The source-only counterpart always stays conditional on successful
finite-fuel execution; no totality result is claimed.
