# Bounded recursive name promotion after the persistent string bracket

This is a source investigation and proposed design, not an implementation,
proof acceptance, or launch plan. The reviewed 694-module candidate and all its
source files remain immutable. The paired JSON and source-audit manifest bind
the source passages used here. All completion and execution flags remain false.

The intended next recursive endpoint is a **successful finite actual
`promote_n` call** on a live typed name, starting with an empty or explicitly
sound name memo. It should construct a live persistent result with the same
canonical name, preserve the eleven promotion-WF clauses, and supply the parent
needed by `pi_nstr_persistent_success`. It must cover anonymous, string and
numeric names, persistent inputs, memo hits, and memo misses. It does not
establish that the call succeeds, bounds native resources, or implement reset.

## Exact upstream control and the two fuels

Pinned `ConRon/Arena/Promote.lean:88-105` defines `promoteN`: fuel zero fails
BEFORE the persistent test; at positive fuel a persistent handle is returned
unchanged; a scratch memo hit is returned unchanged; a miss reads the node,
recursively promotes its prefix at predecessor fuel when present, interns the
rebuilt node persistently, and inserts the original handle/result in the memo.
The anonymous arm has no recursive child. Strings retain the complete payload;
numbers retain their natural-number payload. There is no scratch-table lookup
in `internPersistentN` and no scratch reset in any of these steps.

Pinned `ConAgua/Arena/Promote.lean:188-231` implements those operations as
`pn_arm` and `promote_n`. The actual declarations in generated source are
`AguaCheckerSourceFn1307` and `AguaCheckerSourceFn1347`. The memo is array 146,
with schema `MemoSchema 146 (W 140)`, not one of `walkMemos` (24/41/47/48).
`promote_n` first checks the word fuel, then the tier, then calls `pn_find`.
After a miss it calls `pn_arm(f-1,h)`, probes AGAIN, and passes the NEW probe's
found flag and slot to `pn_put`. The first slot may become stale after recursive
memo growth; never reuse it. Do not silently assume the second probe is a miss:
handle both actual put branches, or separately prove a descendant/exclusion
lemma from ranks and the actual write footprint before specializing it.

`pn_arm` checks raw handle width, scratch visibility, the actual tag and row
count. The string arm loads parent/offset/length BEFORE recursively calling
`promote_n`, then calls `pi_nstr` with the returned parent and saved slice.
The numeric arm similarly loads parent/number before recursion and calls
`pi_nnum`. Caller-local restoration and pool-slice preservation are therefore
essential, even though the original record itself need not be re-read.

There are two distinct fuels:

* `n : nat` in Rocq `exec p n` bounds interpreter execution. Upstream
  `PromoteNRef.pn_rel` uses simultaneous induction on this fuel for
  `promote_n` and `pn_arm`; each actual nested invocation has smaller
  interpreter fuel obtained by unfolding execution.
* `f : word` is a source argument. `promote_n` passes `f-1` to the arm;
  the arm passes that SAME word to the prefix call. Successful execution
  proves `f<>W0`, so `Z.to_nat(U f)=S(Z.to_nat(U(sub f (W1))))` without wrap.
  Do not identify the source word with the interpreter fuel or decrement
  it again in the arm.

The first endpoint is partial correctness for every finite interpreter fuel.
It needs neither a guessed sufficient-fuel premise nor a totality oracle.
Ranks establish child liveness, acyclicity and canonical denotation; they do
not make allocation, memo probes/growth, pool copies or interning succeed.
A later totality theorem must separately supply source fuel (a conservative
`rank h < sourceFuel` suffices for the pure recursion depth), word
representability, concrete capacity/room and successful primitive construction,
then derive a sufficient interpreter fuel. No such theorem is claimed here.

## Proposed name-only typed computation

Define a NEW `nPromoteChecked hashes fuel memo st h`, where `memo` is a finite
handle-to-handle lookup/update model with explicit equality, by the exact source
equations below. This is specification notation, not a new `.v` declaration:

```text
fuel=0                         => None
fuel=S rest, persistent h      => Some(memo,h,st)
fuel=S rest, scratch, memo hit => Some(memo,memo[h],st)
fuel=S rest, scratch, miss:
  read nStoreView st h; failure => None
  Anonymous: checked persistent interning of NAnonymous
  String parent bytes: recursively nPromoteChecked rest parent,
                       then checked persistent interning of NString parent' bytes
  Number parent number: recursively nPromoteChecked rest parent,
                        then checked persistent interning of NNumber parent' number
  on success: insert original h -> result in the returned recursive memo
```

The operation returns `(memo',result,st')`; success carries the concrete checked
results and exact store transitions. It is a name-component projection of the
source `promoteN`, not a claim about the entire `AState`, other three `PMemo`
maps, cache/pin state, or exact source error strings. An option result forgets
error identity; a future complete AM/error correspondence must preserve the
actual `fuel exhausted`, view and capacity errors with an error-valued model.

During the successful typed proof, thread an existential rank through each
`nPersistentInternRank`, rather than resetting ranks or using count as a rank
for every existing node. `n_persistent_rank_old` preserves ranks of every old
live node, including scratch nodes. `n_persistent_checked_spec` gives all
eleven clauses, liveness/persistence of the new node, old views/derived words,
and unchanged typed scratch tables/mode. Add small explicit lemmas showing
these view extensions preserve `nDenoteAux` for all old handles and preserve
canonical `nDenote` using `n_promotion_rank` and canonical-fuel lemmas. The
canonical fuel can change as the persistent count grows; do not compare the
two count-based evaluations by reflexivity.

At a rebuilt string/number node, the result's immediate view has the PROMOTED
parent, so it is generally not equal to the original node's immediate view.
The correct equality is canonical NAME denotation. Use the recursive parent
denotation equality and `n_denote_unfold` to derive that equality; never assume
the old and new handles or immediate views are identical. Derived words of
old live nodes stay equal. Equality of the newly rebuilt node's derived word
to the original can be an additional inductive consequence of the actual
hash recurrence; it is not needed as a hidden premise.

## Memo adequacy is an explicit new invariant

Upstream `PromoteMemo.VP` and `PMemoR` prove only that stored values are the
decoded bounded persistent words represented by the logical memo. They do NOT
require a live node or denotation equality. The persistent-input branch also
returns an arbitrary persistent word without validating its row. Consequently
the upstream successful-run refinement alone cannot discharge the stronger
live-parent premise of the new Rocq string theorem.

Use two separate transparent predicates:

```text
NamePromotionMemoPhysical m memo:
  the actual stamped MemoRelation at array146/control140 represents memo,
  with key (encode h,W0) and value encode r; keys/values are bounded handles.

NamePromotionMemoSound st memo:
  forall key result, memo[key]=Some result ->
    NLive st key /\ NLive st result /\ persistent result=true /\
    nDenote st result=nDenote st key.
```

The soundness premise is an INITIAL structural invariant, clearly stronger
than upstream `PMemoR`; it is not an assumed recursive call result. Prove it
for the empty memo without assumptions and preserve it through every actual
name append and memo update. The primary public entry should specialize to an
actually represented empty memo. A reusable nonempty-memo theorem may expose
the full predicate explicitly. Later `promote_clear`/entry composition must
derive the represented empty memo from its actual epoch-clear execution;
zero-filled storage, epoch reset and arbitrary old maps are not interchangeable.

On a hit, physical MemoRelation plus soundness derives a live persistent result
and canonical equality. On a miss, simultaneous execution induction constructs
the child result. Insertion soundness follows from that constructed equality,
preservation of old views/denotations, and the actual key/value update. No
`recursiveCallCorrect`, `returnedParentLive` or final-frame callback is allowed
as a public premise. No `memo is empty at every recursive call` shortcut is valid.

The generic `memo_find_invoke`, `memo_model_hit`/`memo_model_miss`,
`memo_put_hit_invoke`, `front_memo_put_fresh_invoke` and generic frame machinery
are useful inputs. The latter fresh-put theorem's full-word key codec and
32-bit value relation can be instantiated at schema146, but it does not itself
prove the new semantic soundness invariant or the complete hit/update theorem.
Prove the codec/representation bridge; do not rename `FrontSparseRelation` and
assume it has the stronger meaning. Actual growth/fresh-memory equations must
yield the store/pool/frame preservation. `protected_memo_frame` currently
requires membership in `walkMemos`, which does not include schema146; derive
a separately named frame for146 rather than supplying a false membership fact.

## Branch prerequisites and retained representation overlays

The recursive public context should explicitly contain
`NPromotionWFAt hashes st rank`, `NLive st h`, `NameStores (nStoreGraph st) m`,
`NStoreNumbersFit st`, `NStoreStringsValid st`, `NameStringSlices m`, `PoolOK m`,
and the physical/sound memo predicates. Both fit/validity overlays are genuine
additional invariants, not consequences of the eleven WF clauses or NameStores.
Starting with typed `h` makes `encode h` bounded; any raw-word corollary must
retain `U raw<hmodulus` and prove roundtrip before decoding. Exact code lookups
and constructor bases remain explicit until a loaded wrapper discharges them.

| Branch | Concrete dependency and missing result |
|---|---|
| Persistent input | Actual first fuel guard, then return `encode h`; initial liveness supplies the row. Store, memo, pool and rank unchanged. |
| Memo hit | Actual find and value load, boundedness and physical memo relation, then initial/preserved soundness. No read/view/copy/interner occurs. |
| Anonymous miss | New `pi_nanon` saved-flag decomposition (`Fn1280`), exact nullary actual outcome, full final NameStores and checked persistent result. Existing `AnonPost` alone loses the exact successor store. On a persistent miss, derive that the anonymous table has zero nodes from original `consP` and concrete views, so actual index zero equals `nPersistentFresh`; do not assume it. |
| String miss | Recover parent and full valid StringQuery from the actual NSTR record under NameStores/slices/string-validity. Existing `string_hit_source_record` uses full NWFAt; add an eleven-clause/view-based reader. Derive child liveness from `n_promotion_children`; induction returns a live persistent parent. Transport the saved query through recursive PoolSlKeep, then apply the unchanged `pi_nstr_persistent_success`. |
| Numeric miss | Recover exact parent and natural payload from NNUM, using `NStoreNumbersFit` for word/natural roundtrip. Add a persistent numeric bridge and `pi_nnum` bracket (`Fn1281`), described below. No modulo equivalence for unbounded naturals. |

The numeric blocker is precise: `number_actual_typed` and its projection
wrappers require full `NWFAt`, whereas the flag-cleared store retains scratch
rows and satisfies neither full nor eleven-clause WF. The WF-free
`number_invoke_actual` already derives an actual physical
`NumberActualOutcome` and constructor frame. Starting from ORIGINAL eleven-WF,
derive `NumberEntriesFit` from `n_promotion_cons_p`/`cons_s` plus number-fit,
then use existing table-level numeric find/push projection lemmas. Reflagging
does not change either table's entries. At the actual cleared call, scratch
branches are excluded by the real W0 flag. Derive capacity on the actual miss
from the post tier, derive the off checked result, convert with
`n_persistent_checked_from_off`, and restore the arbitrary saved word exactly.
All WF conclusions refer to the restored typed store. No cleared-WF premise,
scratch miss, canonical-flag assumption, or endpoint callback is added.

The anonymous and numeric results must preserve full NameStores, PoolOK,
NameStringSlices and PoolSlKeep and give exact restored flag/caller locals.
Extend the constructor pool-frame argument to CAnon/CNum using their actual
write sets; preserve string-validity and number-fit through the concrete
persistent operations for ALL three constructors. The current string result
does not list those overlays, so derive them in new companion lemmas without
editing its frozen statement.

## Proposed physical theorem and inductive result

With the explicit context above and exact declarations for `promote_n`,
`pn_arm`, `pn_find`, `pn_put`, all three `pi_n*` functions and their concrete
helper callees, propose:

```text
invoke p (exec p n) "promote_n" [f;encode h] state=Ok(values,final)
  -> exists memo' result st' rank',
     values=[encode result] /\ locals final=locals state /\
     nPromoteChecked hashes (Z.to_nat(U f)) memo st h=Some(memo',result,st') /\
     NPromotionWFAt hashes st' rank' /\
     NLive st' result /\ persistent result=true /\
     nDenote st' result=nDenote st h /\
     NameStores(nStoreGraph st')(heap final) /\
     NamePromotionMemoPhysical(heap final)memo' /\
     NamePromotionMemoSound st' memo' /\
     NStoreNumbersFit st' /\ NStoreStringsValid st' /\
     NameStringSlices(heap final) /\ PoolOK(heap final) /\
     PoolSlKeep(heap state)(heap final) /\
     nScr st'=nScr st /\ nScratchOn st'=nScratchOn st /\
     scratchFlag(heap final)=scratchFlag(heap state) /\
     (forall i v,nStoreView st i=Some v -> nStoreView st' i=Some v) /\
     (forall i,NLive st i -> rank' i=rank i /\
          nStoreDerived st' i=nStoreDerived st i /\ nDenote st' i=nDenote st i).
```

Add the exact finite call decomposition as a transparent conclusion so an
audit can see the second memo probe, both memo put branches and the arm's
saved values. The auxiliary `pn_arm` theorem has the corresponding concrete
arm computation at source fuel `U f`; its child conclusions come from the
simultaneous induction, not a premise. Use genuine successful-call premises
only for the outer actual program and the already-derived nested calls.
The theorem exposes no guessed final heap or logical interner result as input.

An actual name-only write-footprint theorem should conservatively allow both
tiers of record/slot arrays33..38, persistent pool array0/PT0 array62, name
memo array146, and CTL cells0,1,34..39,140,141 until narrower source-derived
frames are established. Exact final CTL[1] equality remains a separate
conclusion. The source audit records the schema and pool declarations; each
actual-operation frame must still be proved. Other promotion
memo arrays147..149 and controls142..147 must be framed. This memory fact
prepares, but does not prove, a nested four-store
`AState`/`FlagsEq` theorem. The broad constructor frame still does not imply
raw scratch NSREC/NSSLOT byte identity. Typed scratch-table equality is enough
for this bounded result; physical reset, slot generations and epoch wrap stay
separate.

## PromoteL boundary and recommended order

`PromoteL.lean` is the LEVEL model/spec file; `PromoteN.lean` holds the NAME
models. Its `plK` has zero/succ/max/imax/param arms. Only param calls
`promote_n(f,name)` then `pi_param`; succ calls one level recursion; max/imax
call two sequential level recursions, threading the first successor memory
into the second. `PromoteLRef` explicitly invokes the name refinement in the
param branch. The new name result would discharge the live persistent name
argument to a future persistent-level parameter theorem, but proving that
the name operation preserves complete typed L/Ls/E stores and synchronized
flags is still required. Do not equate level and name ranks or claim full
`promote_l` from a name-only proof. Level-list promotion passes source fuel
unchanged and has a separate pool-write/intern/reset frontier.

Recommended first implementation is SMALLER than the full recursion: separately
named persistent numeric projection/actual-bracket lemmas and an anonymous
exact-store bracket, with pool/overlay companions. Next implement name memo
codec/actual updates/frames and the reader/query transport. Only then add the
typed recursive computation and the simultaneous actual-call proof. Each
increment gets its own source review, dependency freeze, real compilation and
independent recursive kernel audit; none changes the frozen 694 batch.

The paired dependency-frontier table lists proposed lemma groups and their
ordering. Recursive parent construction remains open until the final actual
call theorem passes. Whole source AM/error correspondence, successful-run
construction/termination, synchronized four-store WF, physical scratch drop,
saved-top restoration, generation/epoch behavior, native compiler/ABI/ISA
refinement and the full final audit remain open. `full_port_complete=false`.
