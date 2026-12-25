(** The outer body duplicates its argument. Every operand after
    the first still contains the open function. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple DLeafMachine AtomCost BottomCost BottomAdmit BottomRawInfer.
From Front Require Import HeadStep.
From Live Require Twins.
From Relay Require GraphResult.
From Least Require Compute Domain DomainRun.
From Weave Require Import Witness.
From Weave Require Pair PairCert Prefix FrameCost.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition pass:=lam b (var 0).
Fixpoint power k:=match k with 0=>id | S n=>Arrows.app (var 0) (power n) end.
Fixpoint nest k x:=match k with 0=>body id | S n=>EApp (call Twins.z x) (nest n x) end.
Definition top k:=power (S k).

Lemma spine k : body (power (S k))=core_apps (EBVar 0) [body (power k)].
Proof. reflexivity. Qed.

Lemma plug k x : instantiate (body (power k)) (call Twins.z x)=nest k x.
Proof. induction k as [|k ih];[reflexivity|]. exact (f_equal (EApp (call Twins.z x)) ih). Qed.

Lemma trace k : Prefix.trace 0 (body (top k)) (body (top k)).
Proof. constructor. right. exists 0,[body (power k)]. reflexivity. Qed.

Lemma inner : derives [b] pass op.
Proof. apply introT,Arrows.lookup. reflexivity. Qed.

Lemma typed k : derives [op] (power k) b.
Proof.
  induction k as [|k ih];[apply introT,Arrows.lookup;reflexivity|].
  apply (@elimT _ _ b);[apply Arrows.lookup;reflexivity|exact ih].
Qed.

Lemma scope k : Arrows.scoped 1 (top k).
Proof. exact (DLeafMachine.scope (typed (S k))). Qed.

Lemma powers k : BottomCost.analyze [op] (power k)=(1,AtomCost.returns b).
Proof. induction k as [|k ih];[reflexivity|]. cbn [power BottomCost.analyze]. now rewrite ih. Qed.

Lemma charge k : Pair.charge b op b pass (top k) [] id=2.
Proof.
  unfold Pair.charge,Pair.bill,Domain.bill,BottomAdmit.budget.
  change (BottomCost.analyze [] (lam op (top k))) with
    (AtomCost.bind_cost op (BottomCost.analyze [op] (power (S k)))).
  rewrite powers. reflexivity.
Qed.

Theorem exact k f : Pair.executes b op b pass (top k) [] id f <-> 2<=f.
Proof.
  rewrite PairCert.exact,charge. split;[tauto|intro le].
  exact (conj le (conj inner (conj (typed (S k)) Witness.typed))).
Qed.

Theorem admitted k : Pair.executes b op b pass (top k) [] id 2.
Proof. apply exact,le_n. Qed.

(** The inlined and doubly contracted programs have finite, exact
    local costs even when the number of uses is arbitrarily large. *)
Lemma identity : Prefix.trace 0 (body id) (body id).
Proof. constructor. left. exists NameAnon,BDefault,(paint atom),(EBVar 0). reflexivity. Qed.

Lemma contracted k : Prefix.trace k (body (Arrows.sub 0 pass (power k))) (body id).
Proof.
  induction k as [|k ih];[exact identity|].
  exact (@Prefix.step k NameAnon BDefault (paint b) (EBVar 0)
    (body (Arrows.sub 0 pass (power k))) [] (body id) ih).
Qed.

Lemma repeated k p : Prefix.trace k
  (body (Arrows.sub 0 (DomainRun.applied b pass p) (power k))) (body id).
Proof.
  induction k as [|k ih];[exact identity|].
  exact (@Prefix.step k NameAnon BDefault (paint b) (body pass) (body p)
    [body (Arrows.sub 0 (DomainRun.applied b pass p) (power k))] (body id) ih).
Qed.

Lemma inlined k p : Prefix.trace (S (S k))
  (body (PairCert.inline b op pass (top k) p)) (body id).
Proof.
  refine (@Prefix.step (S k) NameAnon BDefault (paint op) (body (top k))
    (body (DomainRun.applied b pass p)) [] (body id) _).
  pose proof (@DomainRun.beta op (top k) (DomainRun.applied b pass p)) as swap.
  unfold Domain.value in swap. rewrite swap. apply repeated.
Qed.

Lemma count G t k : derives G t b -> Prefix.trace k (body t) (body id) ->
  Compute.need G t=S k /\ Compute.output G t=body id.
Proof.
  intros ty tr.
  assert (pg:program (ctx G) (body t)) by
    (exists (length G),bottom,t;exact (conj (@GraphResult.bindings G)
      (conj (DLeafMachine.scope ty) eq_refl))).
  set (X:=Compute.need G t).
  assert (curve:forall f,(if X<=?f then Accept (Compute.output G t) else Decline OutOfFuel)=
    if S k<=?f then Accept (body id) else Decline OutOfFuel).
  { intro f. unfold X. rewrite <-(@Compute.exact G t b ty [] [] _ f (@GraphResult.bindings G)),
      (@public_core [] [] _ _ _ pg (BottomRawInfer.support _ _)),(@Prefix.price _ _ _ _ pg tr).
    change (Prefix.fee (body id)) with 1. now replace (k+1) with (S k) by lia. }
  pose proof (curve X) as lo. pose proof (curve (S k)) as hi. rewrite Nat.leb_refl in lo,hi.
  destruct (Nat.leb_spec X (S k)),(Nat.leb_spec (S k) X);try discriminate. split;[lia|congruence].
Qed.

Lemma valid G k : derives G (Arrows.sub 0 pass (power k)) b.
Proof.
  induction k as [|k ih];[apply introT,Arrows.lookup;reflexivity|].
  apply (@elimT _ _ b);[apply introT,Arrows.lookup;reflexivity|exact ih].
Qed.

Theorem contract G k p :
  Compute.need G (PairCert.contract pass (top k) p)=S (S k) /\
  Compute.output G (PairCert.contract pass (top k) p)=body id.
Proof. exact (@count G _ _ (valid G (S k)) (contracted (S k))). Qed.

Theorem inline G k p : derives G p b ->
  Compute.need G (PairCert.inline b op pass (top k) p)=S (S (S k)) /\
  Compute.output G (PairCert.inline b op pass (top k) p)=body id.
Proof.
  intro arg. apply count;[|apply inlined].
  apply (@elimT _ _ op);[apply introT,FrameCost.weaken,typed|].
  apply (@elimT _ _ b);[apply introT,FrameCost.weaken,inner|exact arg].
Qed.

Print Assumptions spine.
Print Assumptions plug.
Print Assumptions trace.
Print Assumptions inner.
Print Assumptions typed.
Print Assumptions scope.
Print Assumptions powers.
Print Assumptions charge.
Print Assumptions exact.
Print Assumptions admitted.
Print Assumptions identity.
Print Assumptions contracted.
Print Assumptions repeated.
Print Assumptions inlined.
Print Assumptions count.
Print Assumptions valid.
Print Assumptions contract.
Print Assumptions inline.
