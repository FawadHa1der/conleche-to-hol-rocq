(** The disagreement already occurs between two well-typed inputs to
    check_defeq, before either of the new declarations is submitted. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory.
From Joint Require Import CallReader SparseGraph ConstantGraph.
From Joint Require HiddenGraph SparseSound Singleton.
From Reach Require Import Probe Positive Read Separate.
From Reach Require Header Switch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition surface := EPi NameAnon BDefault Singleton.B (ESort two).
Definition inferred := VForallE B (VSort u2).
Definition universe := VSort (VLIMax u1 u3).

Theorem compare :
  read [] 1 Header.D1 = Some Header.dom /\
  read [] 0 surface = Some inferred /\
  check_defeq 12 base [] Probe.ctx Header.D1 (ESort two) = Accept tt /\
  check_defeq 12 base [] empty_context surface target1 = Accept tt.
Proof. repeat split; reflexivity. Qed.

Lemma known : Base model.
Proof. constructor; reflexivity. Qed.

Lemma variable : VHasType model 0 [B] (VBVar 0) B.
Proof. exact (VDF_bvar (VLookupZero B [])). Qed.

Lemma beta G a : VHasType model 0 G a B ->
  VIsDefEq model 0 G (VApp motive0 a) (VSort u3) (VSort u4).
Proof. exact (VDF_beta (VHasType_sort model 0 (B::G) u3 I)). Qed.

Lemma observe_type G a : VHasType model 0 G a B ->
  VHasType model 0 G (observe a) (VSort u3).
Proof.
  intro ta.
  pose proof (@VHasType_const model 0 G F (Build_VConstant 1 (recTy (VLParam 0)))
    [u4] eq_refl (Forall_cons u4 I (Forall_nil _)) eq_refl) as r.
  pose proof (VHasType_lam (@tb model 0 known G)
    (VHasType_sort model 0 (B::G) u3 I)) as m.
  pose proof (VHasType_app (@tc model 0 known (prop::G))
    (@VDF_bvar model 0 _ _ _ (VLookupZero prop G))) as c.
  pose proof (VHasType_lam (VHasType_sort model 0 G VLZero I)
    (VDF_defeqDF (VDF_symm (beta c)) (VHasType_sort model 0 (prop::G) u2 I))) as f.
  pose proof (VHasType_app (VHasType_app (VHasType_app r m) f) ta) as app.
  change (VHasType model 0 G (observe a) (VApp motive0 (vliftN 0 0 a))) in app.
  rewrite vliftN_zero in app. exact (VDF_defeqDF (beta ta) app).
Qed.

Theorem inputs :
  VCtxWF model 0 [B] /\
  VHasType model 0 [B] Header.dom (VSort u3) /\
  VHasType model 0 [B] (VSort u2) (VSort u3) /\
  VHasType model 0 [] inferred universe /\
  VHasType model 0 [] target universe /\
  VHasType model 0 [] value inferred.
Proof.
  pose proof (@tb model 0 known []) as b.
  pose proof (VHasType_sort model 0 [B] u2 I) as s.
  pose proof (observe_type variable) as d.
  split; [split; [exact I|exists u1; exact b]|].
  exact (conj d (conj s (conj (VHasType_forallE b s) (conj (VHasType_forallE b d)
    (VHasType_lam b (VHasType_sort model 0 [B] u1 I)))))).
Qed.

(** The sort could even contain a parameter. Its denotation would
    still be independent of the term assignment. *)
Theorem open_failure u : ~VIsDefEqU model 0 [B] Header.dom (VSort u).
Proof.
  intros [T h].
  pose proof (proj1 (ConstantGraph.sound HiddenGraph.hierarchy constants equations h
    (s:=push zero Header.point) (conj I Header.inside))) as pos.
  pose proof (proj1 (ConstantGraph.sound HiddenGraph.hierarchy constants equations h
    (s:=push zero HiddenGraph.empty) (conj I (SparseSound.empty_el _)))) as neg.
  exact (Header.outside (proj2 (neg _) (proj1 (pos _) Header.observed))).
Qed.

Theorem closed_failure : ~VIsDefEqU model 0 [] inferred target.
Proof.
  intro h. pose proof (ConstantGraph.closed_eq HiddenGraph.hierarchy constants equations h) as same.
  assert (test : denote HiddenGraph.sorts meaning zero inferred (ty (arr [] (ty atom)))).
  { split; [intros t m; contradiction|]. right. split; [apply Nat.lt_0_succ|constructor;constructor]. }
  destruct (proj1 (same _) test) as [_ bad].
  destruct bad as (ts & sub & more).
  assert (gone : ts = nil).
  { destruct ts as [|t ts]; [reflexivity|].
    destruct (sub t (or_introl eq_refl)) as [_ [w [no _]]]. contradiction. }
  subst ts. apply (proj1 (zero_case (ty (ty atom)))).
  exists []. split; [intros t m; contradiction|exact more].
Qed.

Print Assumptions compare.
Print Assumptions known.
Print Assumptions variable.
Print Assumptions beta.
Print Assumptions observe_type.
Print Assumptions inputs.
Print Assumptions open_failure.
Print Assumptions closed_failure.
