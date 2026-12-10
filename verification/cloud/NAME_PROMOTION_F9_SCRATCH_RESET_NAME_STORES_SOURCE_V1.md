# F9 physical NameStores reset — source candidate V1

This additive candidate composes the full physical `NameStores` relation with
the exact successful literal `scratch_reset(0)` invocation. The three new Rocq
modules are uncompiled source; no tactic elaboration, compiler, kernel, Lean/HOL
job, generated extractor, original artifact, archive, or process scan occurred.
All earlier source packets and their correction history remain unchanged.
`full_port_complete` and every compiled/proof acceptance flag remain false.

`AguaLArenaScratchResetNameControl.v` derives zero scratch name counts at
CTL[35], CTL[37] and CTL[39], the zero flag at CTL[1], and the required final SCB
bound. Both SCB branches remain literal: wrap ends at 2^32, while the ordinary
branch raises a base below 2^62 by 2^32 without word overflow. The initial CTL62
guard bounds all these concrete controls. It is an explicit guard only in the
pure memory theorem; the successful-call theorem obtains it from the existing
actual invocation equation. The module constructs the dropped physical graph
by retaining the entire persistent tables, replacing all three scratch tables
with exact empties, and setting the scratch flag false. `NameObserved` is then
derived using the exact count and record frame.

`AguaLArenaScratchResetPersistentTables.v` proves that persistent `slotBase` is
zero regardless of the changed SCB. Persistent slot count, values, keys and
layout therefore survive through their unchanged tier-zero arrays. The concrete
anonymous, string and number `TierRelation`s are preserved in full, including
record room/contents, forward and backward cons-map lookup, occupied-slot key
conditions and probe-path reachability. String records include their stored
FNV fingerprint; numeric records keep both words and their FNV hash. The proofs
rewrite concrete already-derived observations; no record/hash/key callback is
assumed. Hash equality is not substituted for full key equality.

`AguaLArenaScratchResetNameStores.v` combines those persistent tiers with the
already-derived final logical scratch-slot emptiness, new zero scratch counts,
both preserved layouts, final flag and final SCB bound. `tier_relation_empty`
discharges each exact empty scratch table. The resulting theorem establishes
the full three-store `NameStores` predicate for the dropped physical graph.
Its successful-call corollary assumes only initial `NameStores`, exact lookup
of the literal mathematical reset function, and finite-fuel successful invoke.
No additional initial invariant or postcondition callback is introduced, and
no layout/capacity premise is added for the other sixteen vacate blocks.

The typed projection corollary uses the existing definition-level
`n_store_graph_drop` identity to return
`NameStores (nStoreGraph (nDropScratch st)) (heap final)`. The persistent tables'
nodes, entire derived columns and cons-map entries are retained by the existing
typed and physical drop definitions. This is not a new numeric Nat/word
injectivity theorem, typed well-formedness theorem, or canonical denotation
theorem. A final optional bundle composes this result with the reviewed pool
composition's `PoolOK` and complete `NameStringSlices` result, using their
existing initial premises.

The first drafts of all three modules are preserved. Persistent-table proof
syntax was refined to use explicit tier-zero array conversion and locally
proved slot equalities before rewriting under quantifiers. No compiler attempt
occurred. The source seal checks exact prior manifests/inputs, the source root
review and independent pool review, complete provisional local imports,
finished proof-script delimiters and absence of new assumptions. Those checks
are not Rocq parsing, tactic success or authoritative `coqdep`.

Finite fixtures use the corrected cursor-before-count checked-list model from
the frozen pool V2 correction. They construct concrete persistent/scratch name
tables with records, finite cons maps, FNV fingerprints, slot values/keys,
Lemire home positions and occupied probe paths. Distinct numeric keys with an
actual FNV collision exercise complete map preservation. They test ordinary
and wrap epochs, both initial flags (including closed nonempty scratch tables),
shifted scratch layouts, exact graph drop, and rejected record/hash/map/slot
corruption. Other table headers deliberately include count four, which does not
supply a `TierLayout`. These supplied-byte transcriptions are not an actual
interpreter receipt or a proof of the unbounded predicates. The physical
`NameStores` predicate itself does not assert typed derived-column/NWF validity;
the fixture's retained derived columns are not such a claim.

Remaining work is the separately reviewed composition with all twelve NWF
clauses and persistent canonical denotation, F8 promotion/reset composition,
the generated checker lookup bridge, authoritative dependencies, actual serial
compilation and recursive independent kernel audits. The broader four-store
arena/checker and actual x64 proof correspondence remain outside this candidate.
No ordinary old `PoolSlKeep`, scratch-key `MemoSound`, `PNContext` preservation,
reachable-state totality, or proof acceptance is inferred.
