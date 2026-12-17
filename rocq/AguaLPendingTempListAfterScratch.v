(** On check_a the two list producers str_ls1 and intern_ls_iw
    are only reachable while the installer's scratch flag is set.
    Neither one can supply the tier-zero miss required by Inserted. *)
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
  AguaLPendingSliceScratch AguaLPendingSliceFrontier AguaLFrontIdGet.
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
Module AguaLPendingTempListAfterScratch.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Others := AguaLPendingTempListAfterStoreCases.Others.
Local Notation loaded := AguaLPendingSliceHandoff.loaded.

Definition remaining owner := existsb (String.eqb owner)
  ["node_const";"pi_ls";"pre_node_const";"rom_levels"].
Lemma cases owner :
  AguaLPendingTempListAfterRemaining.remaining owner = true ->
  AguaLPendingSliceScratch.outside owner = false \/ remaining owner = true.
Proof.
  unfold AguaLPendingTempListAfterRemaining.remaining. intro Pick.
  apply existsb_exists in Pick as [f [Names Same]]. apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction;
    first [right;reflexivity|left;reflexivity].
Qed.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Lemma cannot_insert fuel initial owner k c s i o n :
  site fuel initial owner (Datatypes.S k) c s ->
  AguaLPendingSliceScratch.outside owner = false ->
  Inserted k Ls (heap s) "ls_push" [] i o n -> False.
Proof.
  intros Path Selected [_ [_ [Flag _]]].
  pose proof (AguaLPendingSliceScratch.opened _ _ _ _ _ _ Path Selected) as Open.
  exact (AguaLPendingSliceFrontier.apart
    (eq_trans (eq_sym (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Flag)) Open)).
Qed.

Definition Remaining fuel initial final :=
  forall owner k outputs args s replies t i o n,
    remaining owner = true ->
    site fuel initial owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
    Inserted k Ls (heap s) "ls_push" [] i o n ->
    Pick final Ls i o n -> Inside o n -> n <> W 0 ->
    AguaLPendingTempListFresh.Payload (heap s) o n.

Theorem inserts fuel initial final :
  Remaining fuel initial final -> AguaLPendingTempListAfterRemaining.Remaining fuel initial final.
Proof.
  intros Rest owner k outputs args s replies t i o n Allowed Path Args Run New End Room Nonempty.
  destruct (cases _ Allowed) as [Inside|Other].
  - exfalso. exact (cannot_insert _ _ _ _ _ _ _ _ _ Path Inside New).
  - exact (Rest _ _ _ _ _ _ _ _ _ _ Other Path Args Run New End Room Nonempty).
Qed.

Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  Others abiFuelM (loaded input pins) m ->
  Remaining abiFuelM (loaded input pins) m ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Writes Fresh.
  exact (AguaLPendingTempListAfterStoreCases.persistent _ _ _ _ Hand Writes (inserts _ _ _ Fresh)).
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
End AguaLPendingTempListAfterScratch.
Print Assumptions AguaLPendingTempListAfterScratch.cannot_insert
  AguaLPendingTempListAfterScratch.inserts
  AguaLPendingTempListAfterScratch.persistent
  AguaLPendingTempListAfterScratch.both.
