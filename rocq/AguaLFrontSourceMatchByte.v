(** Physical matcher observations as source natural bytes, at each actually
    reached nonwrapping address. Subsequent proofs derive these bounds from
    the first missing-byte failure, rather than a blanket lookahead premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontByteIn AguaLFrontInputList.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontByteIn AguaLFrontInputList.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMatchByte.
Definition tableNaturals table:=map(fun b:byte=>Z.to_nat(UB b))table.
Lemma table_length table : List.length(tableNaturals table)=List.length table.
Proof. unfold tableNaturals;apply length_map. Qed.
Lemma table_nth table index :
 Z.of_nat(nth index(tableNaturals table)0%nat)=UB(getD(B 0)table(Z.of_nat index)).
Proof.
 rewrite getD_natural;unfold tableNaturals.
 change(Z.of_nat(nth index(map(fun b:byte=>Z.to_nat(UB b))table)(Z.to_nat(UB(B 0))))=UB(nth index table(B 0))).
 rewrite(@map_nth byte nat(fun b=>Z.to_nat(UB b))table(B 0)index);apply Z2Nat.id;apply(UB_range _).
Qed.
Lemma table_nth_bound table index : 0<=Z.of_nat(nth index(tableNaturals table)0%nat)<256.
Proof. rewrite table_nth;apply UB_range. Qed.
Local Opaque word byte U W B UB add.
Lemma full_input_word m index :Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat index<wordModulus ->
 U(frontByteAt m(len8 m 243)(W(Z.of_nat index)))=Z.of_nat(nth index(frontInput m)0%nat).
Proof.
 intros Size Index;unfold len8;rewrite front_input_word by assumption.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite <-Length,firstn_all;reflexivity.
Qed.
Lemma match_byte_natural m table index offset :
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat index<wordModulus ->Z.of_nat offset<wordModulus ->
 eqb(frontByteAt m(len8 m 243)(W(Z.of_nat index)))
 (W(UB(getD(B 0)table(U(W(Z.of_nat offset))))))=
 Nat.eqb(nth index(frontInput m)0%nat)(nth offset(tableNaturals table)0%nat).
Proof.
 intros Size Index Offset;unfold eqb.
 rewrite full_input_word by assumption.
 rewrite(word_constant_value(Z.of_nat offset))by lia.
 rewrite(word_constant_value(UB(getD(B 0)table(Z.of_nat offset))))by
 (pose proof(UB_range(getD(B 0)table(Z.of_nat offset)));unfold wordModulus;lia).
 rewrite <-table_nth.
 destruct(Nat.eqb(nth index(frontInput m)0%nat)(nth offset(tableNaturals table)0%nat))eqn:Equal.
 - apply Nat.eqb_eq in Equal;apply Z.eqb_eq;lia.
 - apply Nat.eqb_neq in Equal;apply Z.eqb_neq;lia.
Qed.
Lemma add_one_natural n :add(W(Z.of_nat n))(W 1)=W(Z.of_nat(Datatypes.S n)).
Proof. rewrite add_word_constants;f_equal;lia. Qed.
End AguaLFrontSourceMatchByte.
Print Assumptions AguaLFrontSourceMatchByte.match_byte_natural.
