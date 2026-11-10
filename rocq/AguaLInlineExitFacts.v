(** Exact all-exit analysis excludes normal continuation; discarded return
    expressions remain safe under the inliner's local renaming. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLInlineShift AguaLInlineConvert.
Import ListNotations AguaL AguaLInlineShift AguaLInlineConvert.
Set Implicit Arguments.
Module AguaLInlineExitFacts.
Theorem all_exit_step c : allExit c=true -> forall p k s t,step p k c s<>Ok (Normal,t).
Proof.
  induction c as [|x e|a i e|a i e|a IHa b IHb|condition a IHa b IHb|condition a IHa| |es|xs f args|e|g e|a u i e|d di a si n|d di a si n|x a i e classes|a u i e]; cbn [allExit]; intro Exit; try discriminate; intros p k s t Run; cbn [step] in Run.
  - apply orb_true_iff in Exit as [A|B].
    + destruct (step p k a s) as [[r u]|err] eqn:E; cbn [bind] in Run; [destruct r|discriminate].
      * exact (IHa A p k s u E).
      * discriminate.
      * discriminate.
    + destruct (step p k a s) as [[r u]|err] eqn:E; cbn [bind] in Run; [destruct r|discriminate].
      * exact (IHb B p k u t Run).
      * discriminate.
      * discriminate.
  - apply andb_true_iff in Exit as [A B].
    destruct (evalC condition s) as [v|err]; cbn [bind] in Run; [destruct v|discriminate].
    + exact (IHa A p k s t Run).
    + exact (IHb B p k s t Run).
  - destruct (evalArgs es s); discriminate.
  - destruct (evalE e s); discriminate.
Qed.
Theorem all_exit_exec c fuel : allExit c=true -> forall p s t,exec p fuel c s<>Ok (Normal,t).
Proof. intro Exit; destruct fuel; intros p s t Run; [discriminate|exact (@all_exit_step c Exit p (exec p fuel) s t Run)]. Qed.
Theorem safe_shift_expr o e : safeExpr (shiftExpr o e)=safeExpr e.
Proof. induction e; cbn [shiftExpr safeExpr]; rewrite ?IHe1,?IHe2; reflexivity. Qed.
Theorem safe_shift_args o es : forallb safeExpr (map (shiftExpr o) es)=forallb safeExpr es.
Proof. induction es; cbn [map forallb]; [reflexivity|rewrite safe_shift_expr,IHes; reflexivity]. Qed.
Print Assumptions all_exit_exec.
End AguaLInlineExitFacts.
