(** Finite histories for the nonempty level slices actually selected
    by live rules. Each leaf is a reachable executable producer. A
    promoted slice has an earlier source history, so the relation assumes
    no width on either side of promotion. Reuse compares only the cells
    of this vector at their physical addresses. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempRuleRows AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLEnvPromoteSlice
  AguaLPendingTempListScratchIwParam AguaLPendingRuleStartRom AguaLPendingRuleStartFill
  AguaLPendingRuleStartPromote AguaLPendingRuleStartSlice AguaLPendingRuleStartStored
  AguaLPendingRuleStartVisit AguaLPendingVisits AguaLIwReset.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleStartFill AguaLPendingVisits AguaLIwReset.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartHistory.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Inductive Produced : mem -> word -> word -> Prop :=
| Rom k es s src d n vs t :
    At "rci_rule" (Datatypes.S k) (Call [0%nat] "rci_lvls_to" es) s ->
    evalArgs es s = Ok [src;d;n] ->
    invoke P (exec P k) "rci_lvls_to" [src;d;n] s = Ok (vs,t) ->
    Produced (heap t) d n
| Nested k es s src n d t :
    At "tgt_stored_rules" (Datatypes.S k) (Call [13%nat;14%nat] "er_from_iw" es) s ->
    evalArgs es s = Ok [src;n] ->
    invoke P (exec P k) "er_from_iw" [src;n] s = Ok ([d;n],t) ->
    Produced (heap t) d n
| Promote k es s depth src n d t :
    At "promote_fire" (Datatypes.S k) (Call [7%nat] "promote_slice" es) s ->
    evalArgs es s = Ok [W 1;depth;src;n] ->
    invoke P (exec P k) "promote_slice" [W 1;depth;src;n] s = Ok ([d],t) ->
    Produced (heap s) src n ->
    Produced (heap t) d n
| Reuse m t d n :
    Produced m d n -> Same m t d n -> Produced t d n.
Definition Histories m := forall q d n,
  AguaLPendingTempRuleRows.Slice m q d n -> Produced m d n.
Lemma extended m t d n :
  Produced m d n ->
  U d + U n <= Z.of_nat (List.length (AguaLEnvRecReadback.active m)) ->
  AguaLEnvPromoteKeep.Keep (AguaLEnvRecReadback.active m) t -> Produced t d n.
Proof. intros Earlier Room Keep. exact (Reuse _ _ _ _ Earlier (prefix _ _ _ _ Room Keep)). Qed.
Theorem filled m d n : Produced m d n -> Filled m d n.
Proof.
  intro History. induction History as
    [k es s src d n vs t Path Args Run
    |k es s src n d t Path Args Run
    |k es s depth src n d t Path Args Run Before IH
    |m t d n Before IH Keep].
  - exact (proj2 (AguaLPendingRuleStartRom.levels _ _ _ _ _ _ _
      (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ Run))).
  - exact (proj2 (proj2 (AguaLPendingRuleStartStored.first input pins _ _ _ _ _ _ _ Path Args Run))).
  - pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args AguaLEnvPromoteSlice.slice_code) as Start.
    exact (proj2 (proj2 (AguaLPendingRuleStartSlice.selected input pins abiFuelM
      k depth src n s [d] t Start Run (AguaLPendingRuleStartPromote.narrow _ _ _ IH)))).
  - exact (later _ _ _ _ Keep IH).
Qed.
Theorem table m : Histories m -> AguaLPendingTempRuleRows.Table m.
Proof.
  intros Earlier q d n Live. exact (env _ _ _ (filled _ _ _ (Earlier _ _ _ Live))).
Qed.
Theorem visit m count last j pc v g k s t :
  Histories m -> Visit m count last j pc v g k s t ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)).
Proof.
  intros Earlier Event.
  exact (AguaLPendingRuleStartVisit.transfer _ _
    (AguaLPendingRuleStartVisit.visit _ _ _ _ _ _ _ _ _ _ Event) (table _ Earlier)).
Qed.
End Loaded.
End AguaLPendingRuleStartHistory.
