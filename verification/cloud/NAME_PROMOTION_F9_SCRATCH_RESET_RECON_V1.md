# F9 reconnaissance: actual scratch reset restores the name invariant

The next concrete milestone is **successful actual `scratch_reset(0)` establishes
the physical representation of `nDropScratch st`, restores full twelve-clause
`NWFAt`, and retains the denotation of persistent live names**. This is a proposed
name-component correspondence, not an implementation, compiled theorem, full
`scratch_drop`, four-store theorem or global reachable-state result. No existing
proof or frozen launch source was changed. All new acceptance flags remain false.

## Existing work and its limits

The root-cleared F8 pair is source-reviewed, with 879 modules / 8,805 edges / 44
targets. Its root record explicitly says no actual compilation or kernel check.
The pair and its corollaries derive the promoted result and actual physical name
postcondition from initial `PNContext`, liveness, exact code and actual successful
execution. They preserve the eleven-clause promotion invariant, not scratch/
persistent freshness. The empty-memo corollary still requires the physical empty
memo; it does not execute an epoch clear.

The exact typed bridge already exists: `n_promotion_drop_full` and
`n_promotion_drop_denotation` in `AguaLArenaTypedNamePromotionWF.v`. They prove the
mathematical store-value reset restores full `NWFAt` without initial freshness.
They do not execute any physical reset. Their predecessor source review explicitly
leaves physical reset open. `n_live_reset`, numeric-fit drop and string-validity
drop lemmas are also available as source dependencies.

The bounded census found no Rocq actual `scratch_reset` or `scratch_drop`
correspondence theorem. It did find `AguaCheckerInstallEntryArrayFrame.v`: its
computed call closure includes `scratch_reset`, and its public theorem frames
arrays 67 and 128 through selected calls including `scratch_enter`. This is useful
existing work, but establishes neither reset memory nor a name store after reset.
No duplicate wrapper around that array-only fact should be introduced.

`AguaLFrontReset*` is a different operation: it clears front counters 70/71/72 and
memos 72/73/74, and explicitly preserves `CTL[1]`. `AguaLTemporaryLevelReset` writes
CTL[192]. Neither realizes arena scratch drop. `AguaLPhysicalGlobalState` proves
compiler/physical `GSet` restoration, not global reachability of typed arena WF.
Typed `EStore`/`AState`, nested drop operations, caches and pins are represented;
those value records alone are not upstream `ArenaD`, `FlagsEq` or `CheckR`.

There is an independently accepted earlier Linux **push/writer** milestone, also
with an 879-module closure but a different plan and seven targets. Its accepted
metadata contains current, hash-equal `AguaLArenaRelation`, `NameStores`, `Pool`,
`TypedNameWF` and zero-loop support; the packet records exact membership for each
selected source. It does not contain the F8 pair or `TypedNamePromotionWF`.
The historical accepted milestone and current F8 source-only plan must not be
confused merely because both have 879 modules. This reconnaissance checks retained
metadata/source hashes only; it does not reopen its objects, receipts or archive.
Absence from that one accepted closure is not a claim that a source never compiled
in any other historical environment.

## Actual upstream definitions

Repository-retained upstream source copies are bound to the existing native header
capture manifest and source inventory. The paired JSON lists original upstream
paths, exact spans and hashes; no original external path is dereferenced.

| Definition or reference | Exact upstream location | Required behavior |
| --- | --- | --- |
| `NStore.dropScratch` | `ConRon/Arena/Store.lean:511` | Keep persistent tables, empty scratch tables, turn the flag off. |
| `EStore.dropScratch` | same file:1439 | Recursively drop Ls/L/N scratch and expression scratch. This wider lift is later. |
| `scratchReset` | `ConAgua/Arena/Scratch.lean:179` | One parameter, sixteen locals, literal `scrHead; scrTail`. |
| `scrHead` / `scrVac` | same file:156 / 116 | At SCB ≥ 2^62, vacate all 19 scratch slot arrays, set SCB to zero. |
| `scrTail` | same file:162 | Increase SCB by 2^32; write flag and all 19 scratch counts; save/restore pool tops; return zero. |
| `scratchReset_spec` | same file:250 | Actual successful invocation yields exact `resetMem (preMem m) f` and caller locals. |
| `consR_resetP`, `consR_resetTop` | `ConAgua/Arena/ScratchRefine.lean:341,401` | Both epoch branches, empty scratch relation, persistent records and pool slices. |
| `scratchReset_dropScratch` | same file:648 | Whole `ArenaD` reference theorem; its larger input relation is not silently available in Rocq. |
| `scratchDrop` | `ConAgua/Arena/Scratch.lean:282` | Calls `flush_caches` before `scratch_reset(0)`. Not the selected first milestone. |
| `dropScratch` | `ConRon/Arena/Core.lean:3690` | Clear caches and update the nested store. Not just a flag write. |

The real reset does not truncate physical arrays or zero every scratch record.
In the ordinary branch, old slots become free against the raised generation base.
At wrap it clears the complete declared scratch slot regions; record arrays remain.
The wrap head sets SCB to zero, but the tail then increments it: final wrap SCB is
2^32, not zero. Both branches remain in the theorem; no `SCB < 2^62` assumption
may remove the wrap branch.

## Proposed theorem and honest premises

The following is statement notation only. `literalScratchReset` and
`literalResetMemory` must be independently checked direct ports of the pinned
definition, not arbitrary programs or relations chosen to satisfy the conclusion.

```text
lookup p "scratch_reset" = Some literalScratchReset
NPromotionWFAt hashes st rank
NStoreNumbersFit st, NStoreStringsValid st
NameStores (nStoreGraph st) (heap state)
NameStringSlices (heap state), PoolOK (heap state)
invoke p (exec p interpreterFuel) "scratch_reset" [W 0] state
  = Ok (values, final)
  -> values = [W 0]
     locals final = locals state
     heap final = literalResetMemory (heap state) (W 0)
     NameStores (nStoreGraph (nDropScratch st)) (heap final)
     NameStringSlices (heap final), PoolOK (heap final)
     NWFAt hashes (nDropScratch st) rank
     NStoreNumbersFit (nDropScratch st), NStoreStringsValid (nDropScratch st)
     scratchFlag (heap final) = W 0
     persistent views/derived words/canonical denotations are unchanged
     every originally live persistent name is still live.
```

The only execution premise is the actual outer successful call, at arbitrary
finite interpreter fuel. It does not assert success, a sufficient fuel, safe
capacity for every other table, or native execution. Successful concrete stores
must derive the needed CTL/PT0 accessibility; avoid adding guessed post-state room
or a supplied reset relation as premises. Initial `NameStores` supplies the three
name-table layouts. If a derivation needs another initial fact, identify and prove
it or expose it explicitly in a later reviewed statement; do not assume the full
postcondition under a renamed callback.

A second, compositional corollary can consume the actual F8 call followed by this
actual reset. F8 supplies the promoted store/rank, result liveness/persistence,
physical stores, slices, PoolOK and representation overlays. The reset theorem
then yields full NWF and the same nonvacuous name at the persistent result. This
does not require redoing F8's simultaneous induction or weakening its statement.

## Missing derivation and reusable support

1. **Exact syntax and execution.** Freeze the full reset syntax, all 19 slot-array
   IDs and count addresses, numeric literals and local renaming. Use existing
   `map_exec_success` to transfer the zero loop into the actual shifted locals;
   `grow_zero_effect` supplies exact cleared intervals once its no-wrap/room
   inequalities are derived. The existing loop is not interchangeable with the
   embedded renamed body without that bridge. Decompose the real successful head,
   19 vacate blocks and tail; derive the exact successor memory and caller frame.
2. **Epoch/table law.** Port the relevant `consR_resetP` argument to the existing
   full `StoreRelation`. The ordinary branch derives raw slot upper bounds from
   decoded `SlotsOK` and node capacity, proves addition does not wrap and old
   scratch slots decode to zero against the raised base. The wrap branch uses
   `TierLayout`, the exact `offset+2`/`n/4` loop and interval result to prove all
   logical slots free while preserving headers, lengths and tier zero. Then use
   `tier_relation_empty`; do not assume free slots or physical record erasure.
3. **Pool and name observations.** Carry the concrete persistent CAnon/CStr/CNum
   record, hash, key and graph relations through SCB/count writes and PT0/top
   updates. Persistent string slices already include tier-zero offsets. Prove
   their live interval remains under the selected saved/active persistent top,
   and retain exact payload bytes and PoolOK. Scratch rows disappear logically,
   so their slice obligations become vacuous; no general live-slice preservation
   across reset is valid.
4. **Full typed restoration and composition.** Apply existing typed drop WF,
   denotation, liveness and overlay lemmas after the physical relation is derived.
   Then compose with the unchanged F8 result. New proofs need source review,
   dependency freezing, real compilation and independent kernel audit before
   any acceptance boundary changes.

Two tempting stronger postconditions are false in general. `PoolSlKeep` requires
exact pool-top equality and preservation of every formerly live scratch slice;
reset deliberately restores the persistent top. `NamePromotionMemoSound` requires
each stored key to remain live, so an old scratch-key entry ceases to be sound
after drop even if its physical memo array is unchanged. Do not return `PNContext`
for the old memo. `scratch_enter` clears the four walk memos, whereas
`promote_clear` at `Promote.lean:854` clears the separate promotion memos. Future
entry composition must derive the correct represented empty promotion memo from
its actual clear, including epoch behavior; physical preservation alone is not
semantic soundness.

## Remaining global boundary

The selected name result leaves L/Ls/E invariants and their synchronized flags,
full `ArenaR`'s nineteen tables and derived columns, `ArenaD`, cache/pin/env tiers
of `CheckR`, `flush_caches` composition, actual promotion-memo entry clear,
initialization and induction over all reachable arena operations open. The bounded
search found no declarations with those upstream relation names in Rocq; existing
component relations must be assembled and proved, not renamed into the whole
relation. Native compiler/ABI/ISA composition, totality and the final recursive
audits remain separate. No F9 or global completion is claimed.
