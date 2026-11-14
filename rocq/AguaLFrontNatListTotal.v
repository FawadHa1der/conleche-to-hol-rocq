(** Natural-list validation terminates within one model transition per input
    byte. Its unique endpoint/count pair is independent of interpreter fuel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontNumEndCode
 AguaLFrontNumEndBounds AguaLFrontNatListCode.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontNumEndCode
 AguaLFrontNumEndBounds AguaLFrontNatListCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListTotal.
Local Opaque word byte U W B UB add eqb numEndValue.
Lemma nat_list_more_progress m index count want next count' want':
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 natListNext m index count want=NatListMore next count' want' ->
 U index<U next /\ U next<=Z.of_nat(List.length(bytes m 243)).
Proof.
 intros Size Step;unfold natListNext in Step.
 destruct(U index<?U(len8 m 243))eqn:Inside;[apply Z.ltb_lt in Inside|discriminate].
 pose proof Inside as WordInside;unfold len8 in Inside;rewrite word_constant_value in Inside by lia.
 assert(Advance:U(add index(W 1))=U index+1).
 { rewrite add_unsigned,word_constant_value by(unfold wordModulus;lia);
   rewrite Z.mod_small;[reflexivity|pose proof(U_range index);lia]. }
 remember(W(UB(getD(B 0)(bytes m 243)(U index))))as c.
 destruct(eqb c(W 32)||(eqb c(W 9)||eqb c(W 13)));[inversion Step;subst;rewrite Advance;lia|].
 destruct(eqb c(W 93));[discriminate|].
 destruct(eqb c(W 44)).
 - destruct(negb(eqb want(W 0)));[discriminate|];inversion Step;subst;rewrite Advance;lia.
 - destruct((U(W 48)<=?U c)&&(U c<=?U(W 57)));[|discriminate].
   unfold natListNumberNext in Step;destruct(eqb want(W 0));[discriminate|].
   destruct(eqb(numEndValue m index)index)eqn:Empty;[discriminate|].
   inversion Step;subst;pose proof(num_end_word_progress m index WordInside Empty)as Bounds.
   unfold len8 in Bounds;rewrite word_constant_value in Bounds by lia;lia.
Qed.
Lemma nat_list_fuel_more fuel larger m index count want values:(fuel<=larger)%nat ->
 natListFuel fuel m index count want=Some values ->natListFuel larger m index count want=Some values.
Proof.
 revert larger index count want;induction fuel as[|fuel IH];intros larger index count want Order Run;[discriminate|].
 destruct larger;[lia|];cbn[natListFuel]in *;
 destruct(natListNext m index count want);[exact Run|eapply IH;[lia|exact Run]].
Qed.
Lemma nat_list_fuel_unique fuel other m index count want left right:
 natListFuel fuel m index count want=Some left ->natListFuel other m index count want=Some right ->left=right.
Proof.
 intros Left Right;destruct(Nat.le_ge_cases fuel other)as[Order|Order].
 - pose proof(nat_list_fuel_more fuel other m index count want left Order Left);congruence.
 - pose proof(nat_list_fuel_more other fuel m index count want right Order Right);congruence.
Qed.
Theorem nat_list_fuel_complete fuel m index count want:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 (List.length(bytes m 243)-Z.to_nat(U index)<fuel)%nat ->exists values,natListFuel fuel m index count want=Some values.
Proof.
 intro Size;revert index count want;induction fuel as[|fuel IH];intros index count want Room;[lia|].
 cbn[natListFuel];destruct(natListNext m index count want)as[values|next count' want']eqn:Next;[eauto|].
 apply IH;destruct(nat_list_more_progress m index count want next count' want' Size Next)as[Progress Bounds].
 pose proof(U_range index);pose proof(U_range next);lia.
Qed.
Definition natListValue m index:=match natListModel(Datatypes.S(List.length(bytes m 243)))m index with
 |Some values=>values|None=>natListError end.
Theorem nat_list_value m index:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 natListModel(Datatypes.S(List.length(bytes m 243)))m index=Some(natListValue m index).
Proof.
 intro Size;unfold natListValue,natListModel.
 destruct((U index<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U index))))(W 91));[|reflexivity].
 destruct(nat_list_fuel_complete(Datatypes.S(List.length(bytes m 243)))m(add index(W 1))(W 0)(W 1)Size ltac:(lia))as[values Run];
 rewrite Run;reflexivity.
Qed.
Theorem nat_list_model_value fuel m index values:Z.of_nat(List.length(bytes m 243))<wordModulus ->
 natListModel fuel m index=Some values ->values=natListValue m index.
Proof.
 intros Size Run;pose proof(nat_list_value m index Size)as Complete;
 unfold natListModel in Run,Complete.
 destruct((U index<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U index))))(W 91));
 [eapply nat_list_fuel_unique;[exact Run|exact Complete]|congruence].
Qed.
End AguaLFrontNatListTotal.
Print Assumptions AguaLFrontNatListTotal.nat_list_value.
