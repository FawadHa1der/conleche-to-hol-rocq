(** Every decoded permanent rule remains after the allocation base. The
    original count guard and allocation ownership establish nonwrapping
    vector addresses, including after later arena extension. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInductivePermanentOwnership
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductiveRulesGeometry.
Import ListNotations X64Words AguaL AguaLFrontInductivePermanentOwnership
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductiveRulesGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRulesVectorGeometry.
Local Opaque U W add mul.
Theorem rule_vector_address_unsigned m base count index:
 U count<4294967296->PermanentOwned m base(mul(W 11)count)->Z.of_nat index<U count->
 U(permanentRuleAddress base index)=U base+11*Z.of_nat index.
Proof.
 intros Count Owned Index.
 assert(Word:U(W(Z.of_nat index))=Z.of_nat index)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 destruct(rule_subrecord m base count(W(Z.of_nat index))Count Owned ltac:(rewrite Word;exact Index))as[Sub[Address Equal]].
 rewrite Word,Nat2Z.id in Equal;rewrite <-Equal,Address,Word;reflexivity.
Qed.
End AguaLFrontInductiveRulesVectorGeometry.
Print Assumptions AguaLFrontInductiveRulesVectorGeometry.rule_vector_address_unsigned.
