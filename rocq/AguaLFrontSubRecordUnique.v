(** Successful record-model runs are independent of evaluator fuel. The
    numeric scalar fallback is compared through its proved unique result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSubBitCode
 AguaLFrontSubSlotsTotal AguaLFrontSubRecordSave AguaLFrontSubRecordValue
 AguaLFrontSubRecordField AguaLFrontSubRecordBody AguaLFrontSubRecordLoop.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSubBitCode
 AguaLFrontSubSlotsTotal AguaLFrontSubRecordSave AguaLFrontSubRecordValue
 AguaLFrontSubRecordField AguaLFrontSubRecordBody AguaLFrontSubRecordLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordUnique.
Local Opaque word byte U W eqb evalBin subBitValue.
Lemma sub_value_unique fuel fuel' value s result result':
 subValueModel fuel value s=Some result ->subValueModel fuel' value s=Some result' ->result=result'.
Proof.
 unfold subValueModel;destruct(U(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat))<=?U(locals s 11%nat));[congruence|].
 destruct(subSaveModel fuel(setLoc s 14(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat))))as[next|]eqn:First;
 destruct(subSaveModel fuel'(setLoc s 14(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat))))as[next'|]eqn:Second;
 cbn[option_map];intros Run Other;try discriminate.
 pose proof(sub_save_unique _ _ _ _ _ First Second);congruence.
Qed.
Lemma sub_field_unique fuel fuel' value s result result':
 subFieldModel fuel value s=Some result ->subFieldModel fuel' value s=Some result' ->result=result'.
Proof.
 unfold subFieldModel;destruct(eqb(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat))(W 0));[congruence|].
 destruct(negb(eqb(evalBin BAnd(locals s 5%nat)(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat)))(W 0)));
 [congruence|apply sub_value_unique].
Qed.
Lemma sub_after_unique fuel fuel' value s result result':
 subAfterModel fuel value s=Some result ->subAfterModel fuel' value s=Some result' ->result=result'.
Proof.
 unfold subAfterModel;destruct(eqb(locals s 10%nat)(W 0));[congruence|].
 destruct(eqb(locals s 10%nat)(W 1));[congruence|apply sub_field_unique].
Qed.
Lemma sub_body_unique fuel fuel' value s result result':
 subBodyModel fuel value s=Some result ->subBodyModel fuel' value s=Some result' ->result=result'.
Proof. unfold subBodyModel;apply sub_after_unique. Qed.
Theorem sub_record_unique fuel fuel' value s result result':
 subRecordFuel fuel value s=Some result ->subRecordFuel fuel' value s=Some result' ->result=result'.
Proof.
 revert fuel' s;induction fuel as[|fuel IH];intros[|fuel']s Run Other;try discriminate.
 cbn[subRecordFuel]in Run,Other.
 destruct(subBodyModel fuel value s)as[[q next]|]eqn:First;[|discriminate].
 destruct(subBodyModel fuel' value s)as[[q' next']|]eqn:Second;[|discriminate].
 pose proof(sub_body_unique _ _ _ _ _ _ First Second)as Same;injection Same as Signal State;subst q' next'.
 destruct q;[eapply IH;eassumption|discriminate|congruence].
Qed.
End AguaLFrontSubRecordUnique.
Print Assumptions AguaLFrontSubRecordUnique.sub_record_unique.
