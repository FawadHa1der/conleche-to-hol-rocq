(** Payload updates affect only the four designated slots. Every control
    register and the complete physical heap are preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatExecution AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution.
Import ListNotations X64Words AguaL AguaLFrontReadNatExecution AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubSlotsFrame.
Definition controlLocal n:=n<>6%nat /\ n<>7%nat /\ n<>8%nat /\ n<>9%nat.
Lemma set_local_other s slot value n:n<>slot ->locals(setLoc s slot value)n=locals s n.
Proof. intro Different;cbn[setLoc locals];destruct(Nat.eqb n slot)eqn:Equal;[apply Nat.eqb_eq in Equal;contradiction|reflexivity]. Qed.
Lemma sub_read_frame fuel s slot t:subReadModel fuel s slot=Some t ->
 heap t=heap s /\ forall n,n<>slot ->locals t n=locals s n.
Proof.
 unfold subReadModel;destruct(AguaLFrontReadNatExecution.readNatModel fuel(heap s)(locals s 13%nat)(locals s 14%nat));
 cbn[option_map];intro Run;[inversion Run;subst;split;[reflexivity|intros;apply set_local_other;assumption]|discriminate].
Qed.
Theorem sub_slots_frame fuel s t:subSlotsModel fuel s=Some t ->
 heap t=heap s /\ forall n,controlLocal n ->locals t n=locals s n.
Proof.
 unfold subSlotsModel.
 destruct(subKey0(locals s 12%nat));[intro Run;destruct(sub_read_frame _ _ _ _ Run)as[Heap Frame];split;[exact Heap|intros n[N6 _];apply Frame;exact N6]|].
 destruct(subKey1(locals s 12%nat));[intro Run;destruct(sub_read_frame _ _ _ _ Run)as[Heap Frame];split;[exact Heap|intros n[_[N7 _]];apply Frame;exact N7]|].
 destruct(eqb(locals s 12%nat)(W 64)).
 - intro Run;inversion Run;subst;split;[reflexivity|intros n[_[N7 _]];apply set_local_other;exact N7].
 - destruct(subKey2(locals s 12%nat));[intro Run;destruct(sub_read_frame _ _ _ _ Run)as[Heap Frame];split;[exact Heap|intros n[_[_[N8 _]]];apply Frame;exact N8]|].
   destruct(eqb(locals s 12%nat)(W 34));[intro Run;destruct(sub_read_frame _ _ _ _ Run)as[Heap Frame];split;[exact Heap|intros n[_[_[_ N9]]];apply Frame;exact N9]|].
   destruct(eqb(locals s 12%nat)(W 56));intro Run;inversion Run;subst;split;try reflexivity.
   + intros n[_[N7[N8 _]]];rewrite !set_local_other;assumption||reflexivity.
Qed.
End AguaLFrontSubSlotsFrame.
Print Assumptions AguaLFrontSubSlotsFrame.sub_slots_frame.
