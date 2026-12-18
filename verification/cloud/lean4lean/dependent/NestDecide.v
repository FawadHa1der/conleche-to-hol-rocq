(** A total executable checker on forms. It validates endpoint formation
    under actual context entries before deciding conversion. Its "None"
    result rejects the input grammar. It makes no claim of ill-typing
    for general LeanPort terms outside this grammar. *)
From Stdlib Require Import List Bool Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  InjectivityPreservation EnvDeclTheory.
From Joint Require Import Nest NestKernel NestExact Pullback PullTrace StratDecLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint levelScope (U : nat) (u : VLevel) :=
  match u with
  | VLZero => true
  | VLSucc l => levelScope U l
  | VLMax l r | VLIMax l r => levelScope U l && levelScope U r
  | VLParam i => i <? U
  end.

Lemma levelScope_iff U u : levelScope U u = true <-> vlevel_wf U u.
Proof.
  induction u; cbn [levelScope vlevel_wf]; try (rewrite andb_true_iff, IHu1, IHu2);
    try tauto. apply Nat.ltb_lt.
Qed.

Fixpoint inferForm (U : nat) (G : list VExpr) (t : Form) :=
  match t with
  | NSort u => if levelScope U u then Some (VLSucc u) else None
  | NVar i =>
      match nth_error G i with
      | Some (VSort u) => if levelScope U u then Some u else None
      | _ => None
      end
  | NPi a b =>
      match inferForm U G a, inferForm U (raw a :: G) b with
      | Some u, Some v => Some (VLIMax u v)
      | _, _ => None
      end
  end.

Lemma inferForm_sound U G t u : inferForm U G t = Some u -> nWF U G t u.
Proof.
  revert G u. induction t as [l|i|a ia b ib]; intros G u h; cbn [inferForm] in h.
  - destruct (levelScope U l) eqn:e; [|discriminate].
    injection h as h. subst. apply wf_sort. now apply levelScope_iff.
  - destruct (nth_error G i) as [[|l| | | |]|] eqn:k; try discriminate.
    destruct (levelScope U l) eqn:e; [|discriminate].
    injection h as h. subst. apply wf_var; [now apply levelScope_iff|now apply nth_sort_lookup].
  - destruct (inferForm U G a) as [v|] eqn:ha; [|discriminate].
    destruct (inferForm U (raw a :: G) b) as [w|] eqn:hb; [|discriminate].
    injection h as h. subst. exact (wf_pi _ _ _ _ _ _ (ia _ _ ha) (ib _ _ hb)).
Qed.

Lemma inferForm_complete U G t u : nWF U G t u -> inferForm U G t = Some u.
Proof.
  induction 1 as [G l wl|G i u wu lk|G a b u v wa ia wb ib]; cbn [inferForm].
  - now rewrite (proj2 (levelScope_iff _ _) wl).
  - now rewrite (lookup_sort _ _ _ lk _ eq_refl), (proj2 (levelScope_iff _ _) wu).
  - now rewrite ia, ib.
Qed.

Fixpoint compareForm (t s : Form) : bool :=
  match t, s with
  | NSort u, NSort v => strat_levelb u v
  | NVar i, NVar j => Nat.eqb i j
  | NPi a b, NPi c d => compareForm a c && compareForm b d
  | _, _ => false
  end.

Theorem compareForm_iff t s : compareForm t s = true <-> Match t s.
Proof.
  revert s. induction t as [u|i|a ia b ib]; intros [v|j|c d]; cbn [compareForm Match].
  all: try solve [split; [discriminate|contradiction]].
  - apply strat_levelb_iff.
  - apply Nat.eqb_eq.
  - now rewrite andb_true_iff, ia, ib.
Qed.

Definition checkForm U G t s :=
  match inferForm U G t, inferForm U G s with
  | Some _, Some _ => Some (compareForm t s)
  | _, _ => None
  end.

Theorem checkForm_domain U G t s :
  checkForm U G t s = None <->
  ~ (exists u v, nWF U G t u /\ nWF U G s v).
Proof.
  split.
  - intros h [u [v [wt ws]]]. unfold checkForm in h.
    rewrite (inferForm_complete wt), (inferForm_complete ws) in h. discriminate.
  - intro h. unfold checkForm. destruct (inferForm U G t) as [u|] eqn:ht;
      destruct (inferForm U G s) as [v|] eqn:hs; try reflexivity.
    exfalso. apply h. exists u,v. split; now apply inferForm_sound.
Qed.

Definition answer (b : bool) (P : Prop) := if b then P else ~ P.

Theorem checkForm_exact E U G t s b :
  Pull E venv_empty -> VCtxWF E U G ->
  (checkForm U G t s = Some b <->
   (exists u v, nWF U G t u /\ nWF U G s v) /\
   answer b (VIsDefEqU E U G (raw t) (raw s))).
Proof.
  intros sim wg. split.
  - unfold checkForm. destruct (inferForm U G t) as [u|] eqn:ht; [|discriminate].
    destruct (inferForm U G s) as [v|] eqn:hs; [|discriminate].
    intro h. injection h as h. subst.
    pose proof (inferForm_sound ht) as wt.
    pose proof (inferForm_sound hs) as ws.
    split; [exists u,v; now split|].
    destruct (compareForm t s) eqn:e; cbn [answer];
      rewrite (pull_exact sim wg wt ws), <- compareForm_iff; congruence.
  - intros [[u [v [wt ws]]] h]. unfold checkForm.
    rewrite (inferForm_complete wt), (inferForm_complete ws).
    destruct b; cbn [answer] in h;
      rewrite (pull_exact sim wg wt ws), <- compareForm_iff in h;
      destruct (compareForm t s); congruence.
Qed.

Corollary checkForm_pure E U G t s b :
  VEnvPureWF E -> VCtxWF E U G ->
  (checkForm U G t s = Some b <->
   (exists u v, nWF U G t u /\ nWF U G s v) /\
   answer b (VIsDefEqU E U G (raw t) (raw s))).
Proof. intro p. exact (@checkForm_exact E U G t s b (pull_pure p)). Qed.

Corollary checkForm_trace ds E U G t s b :
  VEnvDeclsWF ds E -> forallb no_fresh_equations ds = true -> VCtxWF E U G ->
  (checkForm U G t s = Some b <->
   (exists u v, nWF U G t u /\ nWF U G s v) /\
   answer b (VIsDefEqU E U G (raw t) (raw s))).
Proof.
  intros tr ok. exact (@checkForm_exact E U G t s b
      (pull_trace (pull_checked_trace tr ok))).
Qed.

(** An impredicative dependency, a non-sort binder, and an occurrence
    crossing both binders. Swapping two outer variables remains visible
    despite proof irrelevance. *)
Definition crossing (u : VLevel) i :=
  NPi (NSort u) (NPi (NSort u) (NPi (NVar 1) (NVar i))).

Example crossing_accept :
  checkForm 1 [] (crossing (VLParam 0) 2)
    (crossing (VLMax (VLParam 0) VLZero) 2) = Some true.
Proof. reflexivity. Qed.

Example crossing_reject :
  checkForm 1 [] (crossing (VLParam 0) 1) (crossing (VLParam 0) 2) = Some false.
Proof. reflexivity. Qed.

Example crossing_bad_binder :
  checkForm 1 [] (crossing (VLParam 0) 0) (crossing (VLParam 0) 2) = None.
Proof. reflexivity. Qed.

Example crossing_not_equal :
  ~ VIsDefEqU venv_empty 1 []
      (raw (crossing (VLParam 0) 1)) (raw (crossing (VLParam 0) 2)).
Proof.
  exact (proj2 (proj1 (@checkForm_exact _ 1 [] _ _ false (@pull_id venv_empty) I)
                       crossing_reject)).
Qed.

Print Assumptions compareForm_iff.
Print Assumptions checkForm_domain.
Print Assumptions checkForm_exact.
Print Assumptions checkForm_pure.
Print Assumptions checkForm_trace.
Print Assumptions crossing_not_equal.
