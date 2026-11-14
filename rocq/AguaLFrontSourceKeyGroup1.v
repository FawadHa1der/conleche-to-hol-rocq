(** Each actual key group returns exactly the source branch's constructor
    code when selected for its first byte. Byte offsets remain modular here. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontKeyGroup1 AguaLFrontKeyOracle.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontKeyOracle.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceKeyGroup1.
Local Opaque word byte U W B UB add eqb.
Lemma code_if (b:bool) x y : W(Z.of_nat(keyCode(if b then x else y)))=
 if b then W(Z.of_nat(keyCode x)) else W(Z.of_nat(keyCode y)).
Proof. destruct b;reflexivity. Qed.
Lemma group_i m index count :
 AguaLFrontKeyGroup1.groupValue m index count (W 105)=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)105(Z.to_nat(U count))))).
Proof.
 unfold AguaLFrontKeyGroup1.groupValue,AguaLFrontKeyGroup1.groupDecision.
 cbn [decisionValue readCond readExpr evalCmp evalBin localsInit nth locals heap].
 repeat rewrite word_eq_natural by (unfold wordModulus;lia).
 repeat rewrite word_natural_constant by (unfold wordModulus;lia).
 unfold keyOracle,lit1,lit2,lit3,lit4,lit5,lit6,lit7,lit8,lit9,lit10,keyRead.
 cbn beta iota zeta.
 repeat rewrite code_if.
 cbn [keyCode].
 repeat rewrite <-andb_assoc.
 reflexivity.
Qed.
Lemma group_d m index count :
 AguaLFrontKeyGroup1.groupValue m index count (W 100)=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)100(Z.to_nat(U count))))).
Proof.
 unfold AguaLFrontKeyGroup1.groupValue,AguaLFrontKeyGroup1.groupDecision.
 cbn [decisionValue readCond readExpr evalCmp evalBin localsInit nth locals heap].
 repeat rewrite word_eq_natural by (unfold wordModulus;lia).
 repeat rewrite word_natural_constant by (unfold wordModulus;lia).
 unfold keyOracle,lit1,lit2,lit3,lit4,lit5,lit6,lit7,lit8,lit9,lit10,keyRead.
 cbn beta iota zeta.
 repeat rewrite code_if.
 cbn [keyCode].
 repeat rewrite <-andb_assoc.
 reflexivity.
Qed.
Theorem group_selected m index count first : In first [105;100]%nat ->
 AguaLFrontKeyGroup1.groupValue m index count (W(Z.of_nat first))=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)first(Z.to_nat(U count))))).
Proof.
 intro Member;repeat destruct Member as [Member|Member];try contradiction;subst first;
 first [apply group_i|apply group_d].
Qed.
Print Assumptions group_selected.
End AguaLFrontSourceKeyGroup1.
