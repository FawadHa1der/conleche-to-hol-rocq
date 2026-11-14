(** Each actual key group returns exactly the source branch's constructor
    code when selected for its first byte. Byte offsets remain modular here. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontKeyGroup4 AguaLFrontKeyOracle.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontKeyOracle.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceKeyGroup4.
Local Opaque word byte U W B UB add eqb.
Lemma code_if (b:bool) x y : W(Z.of_nat(keyCode(if b then x else y)))=
 if b then W(Z.of_nat(keyCode x)) else W(Z.of_nat(keyCode y)).
Proof. destruct b;reflexivity. Qed.
Lemma group_r m index count :
 AguaLFrontKeyGroup4.groupValue m index count (W 114)=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)114(Z.to_nat(U count))))).
Proof.
 unfold AguaLFrontKeyGroup4.groupValue,AguaLFrontKeyGroup4.groupDecision.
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
Lemma group_v m index count :
 AguaLFrontKeyGroup4.groupValue m index count (W 118)=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)118(Z.to_nat(U count))))).
Proof.
 unfold AguaLFrontKeyGroup4.groupValue,AguaLFrontKeyGroup4.groupDecision.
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
Lemma group_k m index count :
 AguaLFrontKeyGroup4.groupValue m index count (W 107)=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)107(Z.to_nat(U count))))).
Proof.
 unfold AguaLFrontKeyGroup4.groupValue,AguaLFrontKeyGroup4.groupDecision.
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
Lemma group_u m index count :
 AguaLFrontKeyGroup4.groupValue m index count (W 117)=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)117(Z.to_nat(U count))))).
Proof.
 unfold AguaLFrontKeyGroup4.groupValue,AguaLFrontKeyGroup4.groupDecision.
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
Theorem group_selected m index count first : In first [114;118;107;117]%nat ->
 AguaLFrontKeyGroup4.groupValue m index count (W(Z.of_nat first))=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)first(Z.to_nat(U count))))).
Proof.
 intro Member;repeat destruct Member as [Member|Member];try contradiction;subst first;
 first [apply group_r|apply group_v|apply group_k|apply group_u].
Qed.
Print Assumptions group_selected.
End AguaLFrontSourceKeyGroup4.
