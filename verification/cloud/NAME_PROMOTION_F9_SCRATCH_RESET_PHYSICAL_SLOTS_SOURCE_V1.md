# F9 full-reset logical name slots — source candidate V1

This additive two-module packet continues the frozen physical local-laws
candidate. It is source only: no Rocq compiler, tactic elaborator, kernel,
generated checker, actual provider/artifact or operational environment was read
or run. The earlier three local-laws modules and seven execution modules remain
unchanged. All actual acceptance flags and `full_port_complete` remain false.

`AguaLArenaScratchResetSelectedArray.v` derives a generic projection of the full
ordered nineteen-block memory transform. On any selected member, the final
scratch array equals its single `scratchVacMemory` transform in the SCB wrap
branch, or its old array in the ordinary branch. The proof uses only distinct
array identifiers, array-local congruence, and the exact CTL/PT0 write frame.
It requires no layout, size, valid-header, capacity, divisibility or successful
execution hypothesis for the other sixteen blocks. Out-of-range pure stores
and modular cursors remain the existing exact memory operations.

`AguaLArenaScratchResetLogicalSlots.v` combines that projection with the three
initial name-table layouts from `NameStores`. It proves preservation of their
scratch count/offset header words and addresses, and of their scratch layouts.
The name-table wrap interval zeros each logical value address. In the ordinary
branch, the existing raw-slot bound makes the raised-base decode zero. The
resulting final `slotValue` theorem covers both branches and the complete reset
memory, not just an isolated block.

The pure final-slot theorem explicitly states initial CTL62 accessibility. The
conditional successful-call corollary derives that guard from the accepted
literal invocation theorem. Its assumptions remain initial `NameStores`, one
of the three concrete name constructors, exact mathematical lookup of the
literal reset function, and an actual finite-fuel successful `invoke` equation.
The generated checker lookup bridge and actual compiler acceptance remain open.
No new initial invariant, other-table layout, postcondition callback or totality
claim is introduced.

The first source versions of both new modules are preserved. SelectedArray's
initial simplification-heavy array frame was factored through an explicit
`set64` other-array lemma; distinct-list proof syntax was made explicit.
LogicalSlots' concrete membership proof was made explicit before adding the
scratch-layout and successful-call corollaries. No compiler attempt occurred.
One failed filename-only source lookup is retained as such, not as a proof
failure; the subsequent source census located `AguaLArenaSlotGeometry.v`.

The source seal checks all prior packet member hashes, the new completed proof
script syntax and forbidden assumption tokens, the complete provisional local
source closure, preserved drafts, and bounded pure transcriptions. The added
fixtures cover all nineteen selected projections with zero/four/eight/twelve
counts and modular cursors, unrelated-array congruence, and a duplicate-array
counterexample showing why distinctness is needed. They do not authenticate
actual successful source execution. The original 174 local-law fixtures are
also replayed from their exact frozen bytes.

Remaining work includes final scratch record counts and flag, persistent full
`TierRelation`/slot/key/hash/map preservation, physical `NameStores` for the
exact dropped graph, complete invocation-to-pool-top/PT0 composition, final
`PoolOK` and persistent `NameStringSlices`, full twelve-clause NWF and persistent
canonical denotation, F8 composition, generated lookup, actual compilation and
independent recursive kernel audits. No ordinary old `PoolSlKeep`, scratch-key
`MemoSound`, or `PNContext` preservation is claimed. Other reset operations stay
distinct.
