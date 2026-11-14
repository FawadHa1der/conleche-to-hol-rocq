(** Exact early-return layout emitted for the six key classifier groups.
    Each choice is a conditional return tree followed by its fallback tree. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlyFlow.
Import ListNotations X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlyFlow.
Set Implicit Arguments.
Module AguaLFrontKeyDecision.
Inductive decision := Code : word -> decision | Choice : cond -> decision -> decision -> decision.
Fixpoint decisionCode d : stmt := match d with
  | Code v=>Return [Const v]
  | Choice p a b=>Seq (Ite p (decisionCode a) Skip) (decisionCode b) end.
Fixpoint decisionShape d : bool := match d with
  | Code _=>true
  | Choice p a b=>readCondShape p && decisionShape a && decisionShape b end.
Fixpoint decisionValue d s : word := match d with
  | Code v=>v
  | Choice p a b=>if readCond p s then decisionValue a s else decisionValue b s end.
Lemma decision_shape d : readStmtShape (decisionCode d)=decisionShape d.
Proof.
  induction d; cbn [decisionCode decisionShape readStmtShape readExprShape forallb]; [reflexivity|].
  rewrite IHd1,IHd2; destruct (readCondShape c),(decisionShape d1),(decisionShape d2); reflexivity.
Qed.
Lemma decision_value d s : readStmt (decisionCode d) s=Returned [decisionValue d s].
Proof.
  induction d; cbn [decisionCode readStmt decisionValue map readExpr]; [reflexivity|].
  rewrite IHd1,IHd2; destruct (readCond c s); reflexivity.
Qed.
Theorem decision_success p k d s q t : decisionShape d=true ->
  step p k (decisionCode d) s=Ok(q,t) -> q=Returned [decisionValue d s] /\ t=s.
Proof.
  intros Shape Run; destruct (@read_stmt_success p k (decisionCode d) s q t)
    as [Value State]; [now rewrite decision_shape|exact Run|].
  rewrite decision_value in Value; auto.
Qed.
Theorem decision_invoke p fuel name fd d args s vs t :
  lookup p name=Some fd -> body fd=decisionCode d -> decisionShape d=true ->
  invoke p (exec p fuel) name args s=Ok(vs,t) ->
  vs=[decisionValue d (State (heap s) (localsInit args))] /\ t=s.
Proof.
  intros Lookup Body Shape Run.
  destruct (@read_stmt_invoke p fuel name fd args s vs t Lookup) as [Value State].
  - rewrite Body,decision_shape; exact Shape.
  - exact Run.
  - rewrite Body,decision_value in Value; exact (conj Value State).
Qed.
Print Assumptions decision_invoke.
End AguaLFrontKeyDecision.
