(** The ten cursor-based arithmetic and singleton writers cannot
    overlap a persistent row. Only the listed fifteen other owners
    can still create a low-tier obligation. *)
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
  AguaLPendingTempListAfterScratch AguaLPendingTempListAfterTagged.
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
Module AguaLPendingTempListAfterDirect.
Local Notation loaded := AguaLPendingSliceHandoff.loaded.
Local Notation Remaining := AguaLPendingTempListAfterScratch.Remaining.
Definition rest owner := existsb (String.eqb owner)
  ["div_add";"div_shl1";"div_sub";"iw_pool";"ls_put";"name_rec_i";
   "nat_dec";"nat_mad";"pool_copy0";"pre_ls_put";"pre_nat_dec";
   "promote_l_pool";"rom_lit";"stk_pool";"utf8_put"].
Lemma cases owner : owner <> "spn_pool" -> writers owner = true ->
  AguaLPendingTempListAfterTagged.selected owner = true \/ rest owner = true.
Proof.
  unfold writers. intros Other Pick.
  apply existsb_exists in Pick as [f [Names Same]]. apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction;
    first [left;reflexivity|right;reflexivity|exfalso;exact (Other eq_refl)].
Qed.
Lemma tier_one : tierA 0 (W 1) <> tier0 0.
Proof. discriminate. Qed.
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
  AguaLPendingTempListAfterStoreCases.Others abiFuelM (loaded input pins) final.
Proof.
  intros Rest owner k tier j e s u x v i o n Different Writer Known Path Tag Index Value Slot Low Row End Room Hit.
  destruct (cases _ Different Writer) as [Selected|Other].
  - pose proof (AguaLPendingTempListAfterTagged.tier input pins _ _ _ _ _ _ _ _
      Path Selected Tag) as Eq. subst u. exact (False_rect _ (tier_one Low)).
  - exact (Rest _ _ _ _ _ _ _ _ _ _ _ _ Other Known Path Tag Index Value Slot Low Row End Room Hit).
Qed.

Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  Others abiFuelM (loaded input pins) m ->
  Remaining abiFuelM (loaded input pins) m ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Writes Fresh.
  exact (AguaLPendingTempListAfterScratch.persistent _ _ _ _ Hand (stores _ _ _ Writes) Fresh).
Qed.

Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Others abiFuelM (loaded input pins) m ->
  Remaining abiFuelM (loaded input pins) m ->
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
End AguaLPendingTempListAfterDirect.
Print Assumptions AguaLPendingTempListAfterDirect.stores
  AguaLPendingTempListAfterDirect.persistent
  AguaLPendingTempListAfterDirect.both.
