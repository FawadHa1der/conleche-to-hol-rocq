(** WF bulk-source and tier selection observe only declared arrays. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import AguaL AguaLTable AguaLTableFacts AguaLCompilerWF AguaLHeapRestriction AguaLHeapEvaluation.
Import AguaLTable AguaLTableFacts AguaLCompilerWF AguaLHeapRestriction AguaLHeapEvaluation.
Set Implicit Arguments.
Module AguaLHeapSources.
Theorem heap_warr_eq t nl w s u : StateEq t s u -> warrWF nl t w=true -> AguaL.evalWarr w s=AguaL.evalWarr w u.
Proof.
  intros Eq WF; destruct w; [reflexivity|]. cbn [warrWF] in WF; repeat rewrite andb_true_iff in WF.
  destruct WF as [[Dom Operand] Expr]; cbn [AguaL.evalWarr]; rewrite (@heap_expr_eq t nl e s u Eq Expr); reflexivity.
Qed.
Theorem heap_warr_domain t nl w s a : warrWF nl t w=true -> AguaL.evalWarr w s=AguaL.Ok a -> dom64 t a=true.
Proof.
  intros WF Eval; destruct w; cbn [warrWF AguaL.evalWarr] in *.
  - inversion Eval; subst a; exact WF.
  - repeat rewrite andb_true_iff in WF; destruct WF as [[Dom _] _].
    destruct (AguaL.evalE e s); cbn [AguaL.bind] in Eval; [|discriminate].
    inversion Eval; subst a; apply table_tier_domain,Dom.
Qed.
Print Assumptions heap_warr_domain.
End AguaLHeapSources.
