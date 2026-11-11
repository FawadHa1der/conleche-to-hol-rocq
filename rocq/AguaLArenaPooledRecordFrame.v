(** Pure interpretations of the finite record and the two actual pool arrays
    satisfy the existing frame contract. No semantic preservation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaAppendContracts AguaLArenaRecordView.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaAppendContracts AguaLArenaRecordView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPooledRecordFrame.
Theorem pool_outside schema m mf : recordArray schema<>0%nat -> slotArray schema<>0%nat ->
  OutsideEqual schema m mf -> words mf (tier0 0)=words m (tier0 0) /\ words mf (Tiered 0 true)=words m (Tiered 0 true).
Proof.
  intros RA SA [Outside Top]; split; apply Outside; intro Same; apply (f_equal arr) in Same;
    cbn [tier0 tierA arr] in Same; congruence.
Qed.
Definition PooledRecord A schema (interpret:list word->list word->list word->A->Prop) m t i a :=
  interpret (recordWords schema m t i) (words m (tier0 0)) (words m (Tiered 0 true)) a.
Theorem pooled_record_frame A schema interpret hashWords : recordArray schema<>0%nat -> slotArray schema<>0%nat ->
  RecordFrame A schema (PooledRecord A schema interpret) (fun m t i=>hashWords (recordWords schema m t i)).
Proof.
  intros RA SA m mf t i Outside Fields; destruct (pool_outside schema m mf RA SA Outside) as [P0 P1].
  unfold PooledRecord; rewrite (record_words_frame schema m mf t i Fields),P0,P1; split; [auto|reflexivity].
Qed.
Print Assumptions pooled_record_frame.
End AguaLArenaPooledRecordFrame.
