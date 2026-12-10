# Independent F9 scratch-reset source-design review

The proposed **name-component successful-call correspondence** passes this
bounded source-design review. It is suitable for a root decision on the next
implementation milestone. This is not a completed reset proof, compilation,
kernel audit, execution authorization or acceptance of F8/F9.

The independent checker rehashed all 47 author input pins, all 74 exact source
spans, every author-manifest member and all nine retained upstream copies. Each
copy matches both its capture-manifest byte count/hash and its retained source
inventory hash. There were no mismatches. The check binds 60 repository files
in total and includes 32 pure arithmetic/framing boundary cases. It follows no
original-path descriptor and reopens no object, receipt, toolchain, archive or
provider. A separate read of `AguaLTemporaryLevelReset.v` confirms its CTL[192]
operation. The author's bounded census remains a bounded discovery statement,
not an exhaustive semantic absence proof or a claim about all historical builds.

The current F8 root clearance is explicitly source-only: 879 modules, 8,805
edges and 44 targets, with actual compilation/kernel checking false. The older
accepted push/writer metadata binds a different 879-module plan with seven
targets. Thirteen selected current source hashes agree with that plan and its
accepted-review metadata. The selected older closure contains neither the F8
pair nor `AguaLArenaTypedNamePromotionWF`. This comparison does not revalidate
the historical runtime evidence or infer that absent sources never compiled.

The source route is faithful. `scratchReset` has one parameter, sixteen locals
and the literal head followed by the literal tail. The head vacates the nineteen
declared tier-one slot arrays at SCB >= 2^62 and then writes SCB=0. The tail raises
SCB by 2^32, writes the flag and nineteen scratch counts, saves an active tier-zero
pool top to PT0, selects the saved persistent top for argument zero, and returns
zero. Thus the final wrap base is 2^32. Neither the ordinary branch nor wrap may
be omitted. Scratch records and array lengths are not generally erased or
truncated; the representation must instead derive empty logical scratch tables.

The existing source dependencies support the proposed decomposition. Full
`StoreRelation` includes both layouts and decoded slot bounds. `map_exec_success`
provides the injective local-renaming bridge needed by the embedded `mapS (+1)`
loop, while `grow_zero_effect` supplies an exact interval only with its explicit
no-wrap and room hypotheses. `tier_relation_empty` consumes a zero count and
actually free decoded slots. The typed `n_promotion_drop_full` and denotation
lemmas restore twelve-clause NWF from eleven-clause promotion WF without an
initial freshness premise, but do not execute a physical reset.

The implementation must preserve these specific boundaries:

- Initial `NameStores` supplies layouts for **three name tables**, not all
  nineteen tables. Account for every reset block in the exact successful
  execution/memory/frame derivation. Use the three name layouts for their
  logical-slot emptiness proofs; frame the other sixteen blocks without
  silently adding their layouts or capacity. The author confirmed this
  interpretation. If an additional initial fact is genuinely needed, expose
  and review it rather than assuming a reset postcondition.
- Derive CTL and PT0 accessibility from the actual successful outer call.
  A general memory transformer must retain the full wrap/ordinary semantics;
  an asserted reset relation is not a replacement for executing the pinned
  literal syntax. Source fuel and local renaming must remain exact. This is
  conditional correctness, not totality or a promised sufficient fuel.
- In the ordinary branch, derive the raw-slot bound from decoded `SlotsOK`
  and node capacity before raising SCB. In the wrap branch, prove the precise
  `offset+2` interval and `n/4` loop relationship while preserving headers,
  lengths, persistent arrays and relevant record/hash/key observations.
- Carry persistent string payloads across the concrete pool-top selection.
  `RecordSliceLive` supplies the tier-zero offset condition; `PoolSliceLive`
  then gives the relevant active/saved-top bound. Scratch slice obligations
  disappear with their logical records. Do not claim all old slices remain live.
- Compose the derived physical name relation with the existing typed reset
  results and then with the unchanged F8 result. Do not return the old
  `PNContext`: dropping scratch invalidates a memo entry whose key was scratch,
  even if its physical memo cells were preserved.

The two rejected general postconditions are correctly excluded.
`PoolSlKeep.slkeep_top` requires exact old/new pool-top equality, which fails when
the scratch top is replaced by PT0; its live-slice clause can fail as well.
`NamePromotionMemoEntry` requires a live key, and `n_view_reset` makes every
scratch key's view absent. Any preserved old memo may therefore be semantically
unsound. These failures follow the definitions; the pure boundary examples
are illustrations and not counterexamples claimed to be kernel-checked Rocq
states. Actual promotion-memo clearing remains a separate obligation.

The proposal also keeps distinct operations separate. `front_reset` changes
front counters/memos and preserves CTL[1]; temporary-level reset writes CTL[192].
`scratch_enter` clears four walk memos, while `promote_clear` calls the four
promotion clears. `scratch_drop` additionally calls `flush_caches` before reset.
The existing arrays-67/128 frame theorem for selected call closures supplies
neither the reset memory nor the name-store postcondition. The upstream
`scratchReset_dropScratch` reference uses the larger `ArenaD` relation; neither
that input nor prose claims of non-aborting behavior are imported into F9.

There is no blocking defect in this bounded reconnaissance proposal. The above
obligations are mandatory implementation constraints, not newly discharged
proofs. Four-store synchronization, full ArenaR/ArenaD/CheckR, promotion-memo
entry clearing, cache flush, initialization/reachable-state induction,
compiler/ABI/x64 composition, totality and final recursive audits remain open.
All new actual, proof, runtime and resource acceptance flags and
`full_port_complete` remain false.
