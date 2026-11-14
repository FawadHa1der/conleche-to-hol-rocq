(** The exact field step completes whenever the reached numeric span has
    sufficient fuel. Rejected field/value branches need no numeric call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSubBitCode
 AguaLFrontSubSlotsTotal AguaLFrontSubRecordSave AguaLFrontSubRecordValue AguaLFrontSubRecordField.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSubBitCode
 AguaLFrontSubSlotsTotal AguaLFrontSubRecordSave AguaLFrontSubRecordValue AguaLFrontSubRecordField.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordStepTotal.
Definition valueBudget fuel(value:word->word->word->word)s:=
 U(locals s 11%nat)<U(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat)) ->
 (Z.to_nat(U(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat))-U(locals s 13%nat))<fuel)%nat.
Lemma sub_value_complete fuel value s:valueBudget fuel value s ->
 exists q t,subValueModel fuel value s=Some(q,t).
Proof.
 intro Budget;unfold subValueModel;set(endpoint:=value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat)).
 destruct(U endpoint<=?U(locals s 11%nat))eqn:Progress;[eauto|].
 apply Z.leb_gt in Progress;unfold valueBudget in Budget;specialize(Budget Progress).
 destruct(sub_save_complete fuel(setLoc s 14 endpoint)Budget)as[t Run];rewrite Run;eexists;eexists;reflexivity.
Qed.
Theorem sub_field_complete fuel value s:valueBudget fuel value s ->
 exists q t,subFieldModel fuel value s=Some(q,t).
Proof.
 intro Budget;unfold subFieldModel.
 destruct(eqb(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat))(W 0));[eauto|].
 destruct(negb(eqb(evalBin BAnd(locals s 5%nat)(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat)))(W 0)));[eauto|].
 apply sub_value_complete;exact Budget.
Qed.
End AguaLFrontSubRecordStepTotal.
Print Assumptions AguaLFrontSubRecordStepTotal.sub_field_complete.
