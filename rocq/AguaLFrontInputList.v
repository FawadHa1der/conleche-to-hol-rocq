(** Physical input bytes, observed as natural bytes with the exact bounded
    reader's zero sentinel.  No abstract input oracle is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLArenaHandleBitOps.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInputList.
Definition frontInput m := map(fun b=>Z.to_nat(UB b))(bytes m 243).
Lemma getD_natural {A} (d:A) xs i : getD d xs (Z.of_nat i)=nth i xs d.
Proof.
 unfold getD;rewrite getZ_nat;destruct(nth_error xs i) eqn:At.
 - symmetry;eapply nth_error_nth;exact At.
 - apply nth_error_None in At;symmetry;apply nth_overflow;exact At.
Qed.
Local Opaque word byte U W B UB.
Lemma front_input_nth m i :
 Z.of_nat(nth i (frontInput m) 0%nat)=UB(getD (B 0) (bytes m 243) (Z.of_nat i)).
Proof.
 rewrite getD_natural;unfold frontInput.
 change (Z.of_nat(nth i (map(fun b:byte=>Z.to_nat(UB b))(bytes m 243)) (Z.to_nat(UB(B 0)))) = UB(nth i (bytes m 243)(B 0))).
 rewrite (@map_nth byte nat(fun b=>Z.to_nat(UB b))(bytes m 243)(B 0)i);apply Z2Nat.id;apply(UB_range _).
Qed.
Lemma nth_firstn_bounded {A} (d:A) xs ending i :
 nth i (firstn ending xs) d=if Nat.ltb i ending then nth i xs d else d.
Proof.
 revert xs i;induction ending as [|ending IH];intros xs i;[destruct i;reflexivity|].
 destruct xs as [|x xs].
 - destruct i as [|i];[reflexivity|];destruct(Nat.ltb (Datatypes.S i)(Datatypes.S ending));reflexivity.
 - 
 destruct i as [|i];[reflexivity|];cbn[firstn nth Nat.ltb];apply IH.
Qed.
Lemma front_input_word m ending index : Z.of_nat ending<wordModulus -> Z.of_nat index<wordModulus ->
 U(frontByteAt m (W(Z.of_nat ending))(W(Z.of_nat index)))=
 Z.of_nat(nth index (firstn ending (frontInput m)) 0%nat).
Proof.
 intros End Index;unfold frontByteAt;rewrite !(word_constant_value (Z.of_nat _)) by lia.
 rewrite nth_firstn_bounded.
 destruct(Nat.ltb index ending) eqn:Before.
 - apply Nat.ltb_lt in Before;assert (BeforeZ:(Z.of_nat index <? Z.of_nat ending)=true) by (apply Z.ltb_lt;lia);rewrite BeforeZ.
   rewrite U_W,Z.mod_small by (pose proof(UB_range(getD (B 0)(bytes m 243)(Z.of_nat index)));unfold wordModulus;lia).
   symmetry;apply front_input_nth.
 - apply Nat.ltb_ge in Before;assert (BeforeZ:(Z.of_nat index <? Z.of_nat ending)=false) by (apply Z.ltb_ge;lia);rewrite BeforeZ.
   rewrite word_constant_value by (unfold wordModulus;lia);reflexivity.
Qed.
Print Assumptions front_input_word.
End AguaLFrontInputList.
