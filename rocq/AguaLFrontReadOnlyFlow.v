(** Read-only decision trees preserve the complete physical state. A successful
    execution agrees with total default-byte evaluation, including early return
    and short-circuit control. No claim is made that bounds errors coincide. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLFrontReadOnlyExpr.
Import ListNotations AguaL AguaLFrontReadOnlyExpr.
Set Implicit Arguments.
Module AguaLFrontReadOnlyFlow.
Fixpoint readStmtShape c : bool := match c with
  | Skip=>true
  | Seq a b=>readStmtShape a && readStmtShape b
  | Ite p a b=>readCondShape p && readStmtShape a && readStmtShape b
  | Return es=>forallb readExprShape es
  | _=>false end.
Fixpoint readStmt c s : signal := match c with
  | Skip=>Normal
  | Seq a b=>match readStmt a s with Normal=>readStmt b s | q=>q end
  | Ite p a b=>if readCond p s then readStmt a s else readStmt b s
  | Return es=>Returned (map (fun e=>readExpr e s) es)
  | _=>Normal end.
Theorem read_stmt_success p k c s q t : readStmtShape c=true -> step p k c s=Ok(q,t) ->
  readStmt c s=q /\ t=s.
Proof.
  revert s q t; induction c as [|x e|a i e|a i e|c1 IHc1 c2 IHc2|b c1 IHc1 c2 IHc2|b c IHc|
    |es|xs f es|e|g e|a tier i e|da di sa si n|da di bs si n|x bs i e classes|a tier i e];
    intros s q t Shape E; cbn [readStmtShape] in Shape;
    try discriminate; cbn [step readStmt] in *.
  - inversion E; auto.
  - apply andb_true_iff in Shape as [A B].
    destruct (bind_success E) as [[r u] [R F]].
    destruct (IHc1 s r u A R) as [Model State]; subst u; rewrite Model.
    destruct r; [eapply IHc2; eauto|inversion F; auto|inversion F; auto].
  - apply andb_true_iff in Shape as [CA B]. apply andb_true_iff in CA as [C A].
    destruct (bind_success E) as [value [V R]].
    rewrite (@read_cond_success b s value C V).
    destruct value; [eapply IHc1; eauto|eapply IHc2; eauto].
  - destruct (bind_success E) as [vs [V R]].
    rewrite (@read_args_success es s vs Shape V); inversion R; auto.
Qed.
Theorem read_stmt_invoke p fuel f fd args s vs t :
  lookup p f=Some fd -> readStmtShape (body fd)=true ->
  invoke p (exec p fuel) f args s=Ok(vs,t) ->
  vs=retVal (readStmt (body fd) (State (heap s) (localsInit args))) /\ t=s.
Proof.
  intros Lookup Shape E; unfold invoke in E; rewrite Lookup in E.
  destruct (bind_success E) as [[q u] [R F]].
  destruct fuel as [|fuel]; [discriminate|]; cbn [exec] in R.
  destruct (@read_stmt_success p (exec p fuel) (body fd)
    (State (heap s) (localsInit args)) q u Shape R) as [Model State].
  subst u; inversion F; subst; split; [reflexivity|destruct s; reflexivity].
Qed.
Print Assumptions read_stmt_success.
Print Assumptions read_stmt_invoke.
End AguaLFrontReadOnlyFlow.
