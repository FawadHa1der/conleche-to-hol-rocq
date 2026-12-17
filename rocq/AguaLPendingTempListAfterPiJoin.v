(** The promotion loop cannot write the persistent tier. For the
    pi_ls insertion the only remaining obligation is the width of each
    actual promote_l reply in its completed source loop. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLIwResetGraph
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaHandle AguaLArenaLevelPhysicalNodes AguaLArenaStoreReadFrame
  AguaLArenaScratchResetMemory AguaLArenaScratchResetNameFrame AguaLArenaUniverseListPhysical
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath
  AguaLPendingNameHeaders AguaLPendingParamFlow AguaLPendingMemoSortRows
  AguaLPendingLocalCalls AguaLPendingLevelMemo AguaLPendingLqEntry AguaLPendingPhysicalZero
  AguaLPendingPersistentSyntax AguaLPendingPersistentFrame AguaLPendingGraphBoundary
  AguaLPendingRange AguaLPendingPhaseB AguaLPendingItem AguaLPendingHighVisit
  AguaLPendingScratchPool AguaLPendingPoolHistory AguaLPendingPoolArithmetic
  AguaLPendingSliceClosed AguaLPendingDriver AguaLPendingTempHandles
  AguaLPendingTempRuleRows AguaLPendingTempListFresh AguaLPendingTempListRead
  AguaLPendingTempListEntry AguaLPendingTempListHandoff AguaCheckerSourceProgram
  AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases AguaCheckerTable AguaCheckerModeCode
  AguaLPendingSliceHandoff AguaLPendingTempListAfterCells AguaLPendingTempListAfterWrites
  AguaLPendingTempListAfterTrace AguaLPendingTempListAfterLoaded
  AguaLPendingTempListAfterProducers AguaLPendingSliceRows AguaLPendingSliceIntern
  AguaLPendingSliceTrace AguaLPendingTempListAfterRemaining AguaLPendingTempListAfterStoreCases
  AguaLPendingTempListAfterScratch AguaLPendingTempListAfterDirect
  AguaLPendingTempListAfterParsed AguaLPendingTempListAfterDivision
  AguaLPendingTempListAfterPiStore AguaLPendingTempListAfterPi.
Import AguaLPendingTempListAfterWrites AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingTempListAfterCells.
Import AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases.
Import ListNotations X64Words AguaL AguaLIwReset AguaLArenaMemory AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaLArenaScratchResetMemory
  AguaLArenaScratchResetNameFrame AguaLArenaUniverseListPhysical
  AguaLPendingPhaseB AguaLPendingItem AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiJoin.
Local Notation loaded := AguaLPendingSliceHandoff.loaded.
Local Notation Remaining := AguaLPendingTempListAfterPi.Remaining.
Definition rest owner := existsb (String.eqb owner)
  ["nat_dec";"nat_mad";"pool_copy0";"pre_nat_dec";
   "rom_lit";"utf8_put"].
Lemma cases owner : AguaLPendingTempListAfterDivision.rest owner = true ->
  owner = "promote_l_pool" \/ rest owner = true.
Proof.
  unfold AguaLPendingTempListAfterDivision.rest. intro Pick.
  apply existsb_exists in Pick as [f [Names Same]]. apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction;
    first [left;reflexivity|right;reflexivity].
Qed.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Definition Others fuel initial final := forall owner k tier j e s u x v i o n,
  rest owner = true -> constant e = false ->
  site fuel initial owner (Datatypes.S k) (St64T 0 tier j e) s ->
  evalE tier s = Ok u -> evalE j s = Ok x -> evalE e s = Ok v ->
  bound x (words (heap s) (tierA 0 u)) = true -> tierA 0 u = tier0 0 ->
  Pick (heap s) Ls i o n -> Pick final Ls i o n ->
  Inside o n -> Covers o n x -> AguaLPendingTempHandles.Low v.

Theorem stores input pins final :
  Others abiFuelM (loaded input pins) final ->
  AguaLPendingTempListAfterDivision.Others abiFuelM (loaded input pins) final.
Proof.
  intros Rest owner k tier j e s u x v i o n Writer Known Path Tag Index Value Slot Low Row End Room Hit.
  destruct (cases _ Writer) as [Pi|Other].
  - subst owner. pose proof (AguaLPendingTempListAfterPiStore.tier input pins _ _ _ _ _ _ _ Path Tag) as Eq.
    subst u. exact (False_rect _ (AguaLPendingTempListAfterDirect.tier_one Low)).
  - exact (Rest _ _ _ _ _ _ _ _ _ _ _ _ Other Known Path Tag Index Value Slot Low Row End Room Hit).
Qed.

Theorem insertions input pins final :
  Remaining input pins final ->
  AguaLPendingTempListAfterParsed.Remaining abiFuelM (loaded input pins) final.
Proof.
  intros Width k outputs args s replies t i o n.
  exact (AguaLPendingTempListAfterPi.payload input pins k outputs args s replies t i o n final Width).
Qed.
Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  Others abiFuelM (loaded input pins) m ->
  Remaining input pins m ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Writes Fresh.
  exact (AguaLPendingTempListAfterDivision.persistent _ _ _ _ Hand
    (stores _ _ _ Writes) (insertions _ _ _ Fresh)).
Qed.

Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Others abiFuelM (loaded input pins) m ->
  Remaining input pins m ->
  Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)) ->
  AguaLPendingMemoSortRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Small Hand Writes Fresh.
  exact (AguaLPendingTempListHandoff.both input pins m count last j pc v g k s t f base graph
    Small Hand (persistent _ _ _ _ Hand Writes Fresh)).
Qed.
End AguaLPendingTempListAfterPiJoin.
Print Assumptions AguaLPendingTempListAfterPiJoin.stores
  AguaLPendingTempListAfterPiJoin.insertions
  AguaLPendingTempListAfterPiJoin.persistent
  AguaLPendingTempListAfterPiJoin.both.
