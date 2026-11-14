(** Payload updates are total once their actual numeric span fits the fuel.
    No source-number bound or exclusion of the long-number sentinel is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatExecution AguaLFrontReadNatTotal
 AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubRecordSave.
Import ListNotations X64Words AguaL AguaLFrontReadNatExecution AguaLFrontReadNatTotal
 AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubRecordSave.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubSlotsTotal.
Lemma sub_read_complete fuel s slot:
 (Z.to_nat(U(locals s 14%nat)-U(locals s 13%nat))<fuel)%nat ->exists t,subReadModel fuel s slot=Some t.
Proof.
 intro Enough;unfold subReadModel;destruct(read_nat_complete fuel(heap s)(locals s 13%nat)(locals s 14%nat)Enough)as[value Run];
 rewrite Run;eexists;reflexivity.
Qed.
Theorem sub_slots_complete fuel s:
 (Z.to_nat(U(locals s 14%nat)-U(locals s 13%nat))<fuel)%nat ->exists t,subSlotsModel fuel s=Some t.
Proof.
 intro Enough;unfold subSlotsModel.
 destruct(subKey0(locals s 12%nat));[apply sub_read_complete;exact Enough|].
 destruct(subKey1(locals s 12%nat));[apply sub_read_complete;exact Enough|].
 destruct(eqb(locals s 12%nat)(W 64));[eauto|].
 destruct(subKey2(locals s 12%nat));[apply sub_read_complete;exact Enough|].
 destruct(eqb(locals s 12%nat)(W 34));[apply sub_read_complete;exact Enough|].
 destruct(eqb(locals s 12%nat)(W 56));eauto.
Qed.
Theorem sub_save_complete fuel s:
 (Z.to_nat(U(locals s 14%nat)-U(locals s 13%nat))<fuel)%nat ->exists t,subSaveModel fuel s=Some t.
Proof.
 intro Enough;unfold subSaveModel;destruct(sub_slots_complete fuel s Enough)as[t Run];rewrite Run;eexists;reflexivity.
Qed.
Lemma sub_read_unique fuel fuel' s slot t t':
 subReadModel fuel s slot=Some t ->subReadModel fuel' s slot=Some t' ->t=t'.
Proof.
 unfold subReadModel;destruct(readNatModel fuel(heap s)(locals s 13%nat)(locals s 14%nat))as[value|]eqn:First;
 destruct(readNatModel fuel'(heap s)(locals s 13%nat)(locals s 14%nat))as[value'|]eqn:Second;
 cbn[option_map];intros Run Other;try discriminate.
 pose proof(read_nat_unique _ _ _ _ _ _ _ First Second);congruence.
Qed.
Theorem sub_slots_unique fuel fuel' s t t':
 subSlotsModel fuel s=Some t ->subSlotsModel fuel' s=Some t' ->t=t'.
Proof.
 unfold subSlotsModel.
 destruct(subKey0(locals s 12%nat));[apply sub_read_unique|].
 destruct(subKey1(locals s 12%nat));[apply sub_read_unique|].
 destruct(eqb(locals s 12%nat)(W 64));[congruence|].
 destruct(subKey2(locals s 12%nat));[apply sub_read_unique|].
 destruct(eqb(locals s 12%nat)(W 34));[apply sub_read_unique|].
 destruct(eqb(locals s 12%nat)(W 56));congruence.
Qed.
Theorem sub_save_unique fuel fuel' s t t':
 subSaveModel fuel s=Some t ->subSaveModel fuel' s=Some t' ->t=t'.
Proof.
 unfold subSaveModel;destruct(subSlotsModel fuel s)as[slots|]eqn:First;
 destruct(subSlotsModel fuel' s)as[slots'|]eqn:Second;
 cbn[option_map];intros Run Other;try discriminate.
 pose proof(sub_slots_unique _ _ _ _ _ First Second);congruence.
Qed.
End AguaLFrontSubSlotsTotal.
Print Assumptions AguaLFrontSubSlotsTotal.sub_save_complete.
Print Assumptions AguaLFrontSubSlotsTotal.sub_save_unique.
