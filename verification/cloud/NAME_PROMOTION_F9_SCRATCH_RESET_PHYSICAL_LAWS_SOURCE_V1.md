# F9 physical reset local laws — source candidate V1

This additive candidate supplies local mathematical steps toward physical name
reset. It does not complete physical `NameStores`, `nDropScratch`, full twelve
clause `NWF`, or persistent canonical denotation correspondence. No Rocq parser,
tactic elaborator, compiler, kernel, generated checker, original artifact, or
actual proof job was accessed. All acceptance and actual-execution flags remain
false, including `full_port_complete`.

The accepted seven execution modules and their source/peer/root evidence remain
byte-for-byte unchanged. Authority is the existing F9 root design
`name-promotion-f9-scratch-reset-root-design-review-v1.json` and the later literal
execution root source review. This is source implementation under that bounded
scope, not execution authorization.

## Implemented local source statements

`AguaLArenaScratchResetSlotLaws.v` derives a raw-slot bound from `slotDecode`, then
shows an ordinary epoch increase by 2^32 makes each old bounded name slot free.
The old SCB is below 2^62; all three name stores provide a stronger 2^26 node
capacity than the generic lemma's 2^30 bound. `SlotsOK` supplies the decoded-slot
bound. The new epoch does not wrap as a 64-bit word under these hypotheses.

The same module extracts exactly three scratch `TierLayout`s from `NameStores`.
For a single selected name-table vacate block, existing `grow_arithmetic` and
`zero_iterations_effect` establish its exact zero interval. This uses the name
table's count-divisible-by-eight, size, offset and room conditions. It adds no
layout, capacity, count-divisibility or callback premise for the other sixteen
blocks. The ordinary result still mentions initial raw slots and the raised
base; the wrap result still concerns one selected block. Identifying them with
the final nineteen-block reset memory is explicitly open.

`AguaLArenaScratchResetNameFrame.v` derives concrete preservation of all three
name record arrays, all tiered pool words, raw pool reads and name byte slices
from the exact reset's `ScratchFrame`. Persistent slot arrays are outside its
write set. Persistent count reads are separately proved using the actual CTL
write indices; an arbitrary `ScratchFrame` would not suffice for those reads.
The resulting statements preserve persistent `NameTierObserved` and the exact
`physicalNameNode` read function. They are not yet full persistent `TierRelation`
or canonical-denotation theorems. No general lifetime or old scratch-key frame
is inferred from byte preservation.

`AguaLArenaScratchResetPoolLaws.v` defines the candidate restored frontier `q` as
the old top when its pool tier is zero, otherwise the old saved top. Existing
`PoolOK` gives `q` within the low pool and below 2^40. For a persistent live slice,
`RecordSliceLive` supplies offset < 2^40. In the high-top branch, the existing
`PoolSliceLive` alternatives therefore force the slice to end below the saved
frontier. No additional `CoreModeOK` hypothesis is needed for this arithmetic.

The pool module also derives initial PT0 accessibility from an actual successful
zero-reset **top step**. Its pure `scratchTopMemory` frontier theorem states its
two access guards explicitly and derives both final top and saved top equal to
`q`; persistent slice liveness follows for that top-memory step. These are not
postcondition callbacks. Their composition through the complete invocation and
preceding phase frames has not been implemented in this packet.

## Precise access limitation

`poolWithoutPT0` is a finite narrow counterexample to deriving PT0 room from
`PoolOK` alone: CTL contains `[0]`, both pools and PT0 are empty, and all missing
reads default to zero. `PoolOK` holds, but PT0 index zero is out of bounds.
This does **not** refute a full `NameStores` plus successful-reset theorem.
Successful top execution checks the necessary PT0 access. No strengthened
initial bridge is proposed: the remaining task is to compose that success fact
through the accepted literal invocation and memory frames.

## Evidence and remaining composition

The packet preserves all three first drafts. PoolLaws was then refined to make
the concrete example's transparency explicit, prove guarded top/saved equalities,
and carry persistent slice liveness through the isolated top-memory step. No
compiler attempt occurred. The source seal checks comment-aware imports,
balanced delimiters, completed proof-script syntax, forbidden assumption tokens,
the complete provisional local source closure, all accepted execution hashes,
and finite integer/list transcriptions. These checks do not establish Rocq
parsing, tactic success, or logical soundness.

The fixtures include boundary epochs, overlarge-raw-slot rejection, modular
counterexamples outside the ordinary hypotheses, low/high pool frontiers,
old scratch-slice invalidation, and complete nineteen-block memory transcriptions.
Only the three name blocks receive layout-shaped fixture headers; other blocks
include zero, four and twelve slot counts. The fixtures test the stated
transcription, not an authenticated generated checker or a Rocq theorem.

The next source work remains:

1. Lift name-table zero intervals through the full ordered nineteen-block list
   and preserve their headers without other-table layout assumptions.
2. Connect ordinary raised-base and wrap-zero results to final `slotValue`,
   derive final scratch counts/flag, and preserve the two name layouts.
3. Carry the PT0 guard and initial frontier through the actual successful outer
   invocation and earlier phases; establish full-reset final top/saved and PoolOK.
4. Preserve the complete persistent relation, key/handle maps, hashes and slots;
   establish scratch `tier_relation_empty` and physical `NameStores` for the
   exact dropped graph.
5. Compose physical slices, the full twelve-clause typed NWF result and persistent
   denotation, then F8 promotion/reset; establish the generated lookup bridge.
6. Obtain separately scheduled authoritative dependency analysis, compilation,
   independent review and recursive kernel audits.

Ordinary old `PoolSlKeep`, scratch-key `MemoSound`, and `PNContext` preservation
across reset are not claimed. `front_reset` and temporary-level reset remain
distinct operations. Finite-fuel successful execution is not totality.
