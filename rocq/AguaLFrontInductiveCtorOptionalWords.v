(** The two optional constructor pairs are disjoint from every other field
    and from each other's value cell, with no word-address wrapping. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceSlots.
Import X64Words AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorOptionalWords.
Theorem ctor_optional_successor index:(index<2)%nat->
 add(W(Z.of_nat(ctorOptionalOffset index)))(W 1)=W(Z.of_nat(ctorOptionalOffset index+1)).
Proof. intro Bound;destruct index as[|[|index]];try reflexivity;lia. Qed.
Theorem ctor_optional_word_bound index:(index<2)%nat->(ctorOptionalOffset index+1<10)%nat.
Proof. intro Bound;destruct index as[|[|index]];cbn[ctorOptionalOffset];lia. Qed.
Theorem ctor_optional_other_value index other:(index<2)%nat->(other<2)%nat->index<>other->
 W(Z.of_nat(ctorOptionalOffset index))<>add(W(Z.of_nat(ctorFieldOffset other)))(W 1)/\
 add(W(Z.of_nat(ctorOptionalOffset index)))(W 1)<>add(W(Z.of_nat(ctorFieldOffset other)))(W 1).
Proof.
 intros Index Other Different;do 2(destruct index as[|index];[do 2(destruct other as[|other];[try congruence;vm_compute;intuition discriminate|]);lia|]);lia.
Qed.
End AguaLFrontInductiveCtorOptionalWords.
Print Assumptions AguaLFrontInductiveCtorOptionalWords.ctor_optional_other_value.
