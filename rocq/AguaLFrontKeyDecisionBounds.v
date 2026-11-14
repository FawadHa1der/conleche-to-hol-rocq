(** Length equality branches refine the physical read bound of the actual
    key decision tree. Every accepted syntactic certificate is proved safe. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe
 AguaLFrontKeyDecision AguaLFrontDecisionComplete AguaLFrontKeyReadBounds.
Import ListNotations X64Words AguaL AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe
 AguaLFrontKeyDecision AguaLFrontDecisionComplete AguaLFrontKeyReadBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyDecisionBounds.
Definition keyCountTest c:=match c with Compare Eq(Var 1)(Const count)=>Some count|_=>None end.
Lemma key_count_exact c count:keyCountTest c=Some count ->c=Compare Eq(Var 1)(Const count).
Proof.
 unfold keyCountTest;intro Test.
 repeat match type of Test with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate end.
 inversion Test;subst;reflexivity.
Qed.
Fixpoint keyDecisionBound bound d:=match d with
 |Code _=>true
 |Choice c yes no=>keyCondBound bound c &&
  keyDecisionBound(match keyCountTest c with Some count=>U count|None=>bound end)yes &&
  keyDecisionBound bound no end.
Local Opaque word byte U W B UB add eqb.
Theorem key_decision_bound_safe d:forall bound s,keyDecisionBound bound d=true ->
 U(locals s 0%nat)+U(locals s 1%nat)<Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 0%nat)+bound<Z.of_nat(List.length(bytes(heap s)243)) ->DecisionSafe d s.
Proof.
 induction d as[value|c yes IHyes no IHno];intros bound s Checked Span Bound;[exact I|].
 cbn[keyDecisionBound]in Checked;apply andb_true_iff in Checked as[Both No].
 apply andb_true_iff in Both as[Condition Yes];cbn[DecisionSafe];split.
 - apply key_cond_bound_safe with(bound:=bound);assumption.
 - destruct(readCond c s)eqn:Result.
   + apply IHyes with(bound:=match keyCountTest c with Some count=>U count|None=>bound end);try assumption.
     destruct(keyCountTest c)as[count|]eqn:Test;[|exact Bound].
     apply key_count_exact in Test;subst c;cbn[readCond readExpr evalCmp]in Result.
     apply X64Words.eqb_spec in Result;rewrite <-Result;exact Span.
   + apply IHno with(bound:=bound);assumption.
Qed.
Theorem key_decision_safe d s:keyDecisionBound 0 d=true ->
 U(locals s 0%nat)+U(locals s 1%nat)<Z.of_nat(List.length(bytes(heap s)243)) ->DecisionSafe d s.
Proof.
 intros Checked Span;apply key_decision_bound_safe with(bound:=0);try assumption.
 pose proof(U_range(locals s 1%nat));lia.
Qed.
End AguaLFrontKeyDecisionBounds.
Print Assumptions AguaLFrontKeyDecisionBounds.key_decision_safe.
