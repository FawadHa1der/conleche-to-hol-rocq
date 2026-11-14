(** Successful checked byte expressions refine the same total byte-default
    computation used by the frontend classifier. Failures are not equated:
    an out-of-bounds L read may fail where the total source reads zero. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLFrontReadOnlyExpr.
Fixpoint readExprShape e : bool := match e with
  | Const _ | Var _=>true
  | Binary _ a b=>readExprShape a && readExprShape b
  | Ld8 _ i=>readExprShape i
  | _=>false end.
Fixpoint readExpr e s : word := match e with
  | Const v=>v | Var x=>locals s x
  | Binary op a b=>evalBin op (readExpr a s) (readExpr b s)
  | Ld8 a i=>W (UB (getD (B 0) (bytes (heap s) a) (U (readExpr i s))))
  | _=>W 0 end.
Lemma bind_success A B (r : result A) (f : A -> result B) v :
  bind r f=Ok v -> exists x,r=Ok x /\ f x=Ok v.
Proof. destruct r; cbn [bind]; [eauto|discriminate]. Qed.
Arguments bind_success {A B r f v} _.
Lemma read_expr_success e s v : readExprShape e=true -> evalE e s=Ok v -> readExpr e s=v.
Proof.
  revert v; induction e; intros v Shape E; cbn [readExprShape] in Shape; try discriminate;
    cbn [evalE readExpr] in *.
  - inversion E; reflexivity.
  - inversion E; reflexivity.
  - apply andb_true_iff in Shape as [A B].
    destruct (bind_success E) as [x [X R]].
    destruct (bind_success R) as [y [Y F]].
    rewrite (IHe1 x A X),(IHe2 y B Y); inversion F; reflexivity.
  - destruct (bind_success E) as [j [J R]]. rewrite (IHe j Shape J).
    unfold ld8,mapResult,checked in R.
    destruct (getZ (bytes (heap s) n) (U j)) eqn:Get; cbn [bind] in R; try discriminate.
    unfold getD; rewrite Get; inversion R; reflexivity.
Qed.
Arguments read_expr_success {e s v} _ _.
Fixpoint readCondShape c : bool := match c with
  | Compare _ a b=>readExprShape a && readExprShape b
  | CAnd a b | COr a b=>readCondShape a && readCondShape b
  | CNot a=>readCondShape a end.
Fixpoint readCond c s : bool := match c with
  | Compare op a b=>evalCmp op (readExpr a s) (readExpr b s)
  | CAnd a b=>readCond a s && readCond b s
  | COr a b=>readCond a s || readCond b s
  | CNot a=>negb (readCond a s) end.
Lemma read_cond_success c s v : readCondShape c=true -> evalC c s=Ok v -> readCond c s=v.
Proof.
  revert v; induction c; intros v Shape E; cbn [readCondShape evalC readCond] in *.
  - apply andb_true_iff in Shape as [A B].
    destruct (bind_success E) as [x [X R]].
    destruct (bind_success R) as [y [Y F]].
    rewrite (read_expr_success A X),(read_expr_success B Y); inversion F; reflexivity.
  - apply andb_true_iff in Shape as [A B].
    destruct (bind_success E) as [x [X R]]. rewrite (IHc1 x A X).
    destruct x; cbn [andb] in *; [eapply IHc2; eauto|inversion R; reflexivity].
  - apply andb_true_iff in Shape as [A B].
    destruct (bind_success E) as [x [X R]]. rewrite (IHc1 x A X).
    destruct x; cbn [orb] in *; [inversion R; reflexivity|eapply IHc2; eauto].
  - destruct (bind_success E) as [x [X R]]. rewrite (IHc x Shape X); inversion R; reflexivity.
Qed.
Lemma read_args_success es s vs : forallb readExprShape es=true -> evalArgs es s=Ok vs ->
  map (fun e=>readExpr e s) es=vs.
Proof.
  revert vs; induction es as [|e es IH]; intros vs Shape E; cbn [forallb evalArgs map] in *.
  - inversion E; reflexivity.
  - apply andb_true_iff in Shape as [A B].
    destruct (bind_success E) as [x [X R]]. destruct (bind_success R) as [xs [XS F]].
    rewrite (read_expr_success A X),(IH xs B XS); inversion F; reflexivity.
Qed.
Print Assumptions read_cond_success.
End AguaLFrontReadOnlyExpr.
