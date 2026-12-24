(** Arbitrarily many visible binders, one executable beta batch.
    All arguments are the same term, the last one is returned. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence.
From Joint Require Import CallReader ArrowReader ArrowMachine WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint tower a n :=
  match n with
  | 0 => EBVar 0
  | S k => ELam NameAnon BDefault a (tower a k)
  end.
Definition pack a n t := core_apps (tower a (S n)) (repeat t (S n)).
Fixpoint ladd A n :=
  match n with
  | 0 => VBVar 0
  | S k => VLam A (ladd A k)
  end.
Fixpoint many x n f :=
  match n with
  | 0 => f
  | S k => many x k (VApp f x)
  end.
Definition bundle A n x := many x (S n) (ladd A (S n)).

Lemma collect a n t vs : core_beta_collect (tower a (S n)) (repeat t (S n)) vs = t.
Proof. revert vs. induction n;intro vs;[reflexivity|apply IHn]. Qed.

Theorem one_batch a n t ds ps g f :
  core (S f) ds ps g (pack a n t) = core f ds ps g t.
Proof.
  unfold pack. cbn [tower repeat]. rewrite apply_batch.
  f_equal. exact (collect a n t []).
Qed.

Lemma read_tower ps a A n : (forall d, read ps d a = Some A) ->
  forall d, read ps d (tower a (S n)) = Some (ladd A (S n)).
Proof.
  intro r. induction n;intro d.
  - cbn [tower read ladd]. now rewrite r.
  - change (read ps d (ELam NameAnon BDefault a (tower a (S n))) =
      Some (VLam A (ladd A (S n)))).
    cbn [read]. now rewrite r,IHn.
Qed.

Lemma read_many ps d x t n : read ps d t = Some x ->
  forall f F, read ps d f = Some F ->
  read ps d (core_apps f (repeat t n)) = Some (many x n F).
Proof.
  intro rt. induction n;intros f F r;[exact r|].
  cbn [many repeat]. apply IHn. cbn [read]. now rewrite r,rt.
Qed.

Theorem reading ps d a A n t x : (forall k, read ps k a = Some A) ->
  read ps d t = Some x -> read ps d (pack a n t) = Some (bundle A n x).
Proof. intros ra rt. exact (@read_many ps d x t (S n) rt _ _ (read_tower n ra d)). Qed.

Lemma closed_ladd A n : (forall k, vclosedN k A) ->
  forall k, vclosedN k (ladd A (S n)).
Proof.
  intro cl. induction n;intro k;split;auto. cbn [ladd vclosedN]. lia.
Qed.

Lemma carry x n f g : contract f g -> contract (many x n f) (many x n g).
Proof.
  revert f g. induction n;intros f g h;[exact h|].
  cbn [many]. apply IHn,fn,h.
Qed.

Theorem path A n x : (forall k, vclosedN k A) -> steps (S n) (bundle A n x) x.
Proof.
  intro cl. induction n.
  - pose proof (beta A (VBVar 0) x) as b. cbn in b. rewrite vliftN_zero in b.
    exact (then_step b (stop _)).
  - refine (then_step _ IHn).
    unfold bundle. change (contract (many x (S n) (VApp (VLam A (ladd A (S n))) x))
      (many x (S n) (ladd A (S n)))).
    apply carry. pose proof (beta A (ladd A (S n)) x) as b.
    unfold vinst0 in b. now rewrite (@vclosedN_vinst_eq _ _ _ (closed_ladd n cl 0)) in b.
Qed.

Fixpoint arrows A n := match n with 0 => A | S k => VForallE A (arrows A k) end.

Lemma closed_arrows A n : (forall k, vclosedN k A) ->
  forall k, vclosedN k (arrows A n).
Proof. intro cl. induction n;intro k;[apply cl|split;auto]. Qed.

Section Typed.
Context {E:VEnv} {U:nat} {A:VExpr} {u:VLevel}
  (cl:forall k, vclosedN k A) (ok:forall G, VHasType E U G A (VSort u)).

Lemma typed_ladd n : forall G, VHasType E U G (ladd A (S n)) (arrows A (S n)).
Proof.
  induction n;intro G;eapply VHasType_lam;try exact (ok G).
  - pose proof (@VDF_bvar E U _ _ _ (VLookupZero A G)) as b.
    unfold vlift in b. rewrite (@vclosedN_vliftN_eq _ 1 0 (cl 0)) in b. exact b.
  - apply IHn.
Qed.

Lemma typed_many G x n : VHasType E U G x A ->
  forall f, VHasType E U G f (arrows A n) -> VHasType E U G (many x n f) A.
Proof.
  intro ty. induction n;intros f h;[exact h|].
  cbn [many]. apply IHn. cbn [arrows] in h. pose proof (VHasType_app h ty) as b.
  unfold vinst0 in b. rewrite (@vclosedN_vinst_eq _ _ _ (closed_arrows n cl 0)) in b. exact b.
Qed.

Theorem typed G x n : VHasType E U G x A -> VHasType E U G (bundle A n x) A.
Proof. intro ty. apply typed_many;[exact ty|apply typed_ladd]. Qed.
End Typed.

Print Assumptions collect.
Print Assumptions one_batch.
Print Assumptions read_tower.
Print Assumptions read_many.
Print Assumptions reading.
Print Assumptions closed_ladd.
Print Assumptions carry.
Print Assumptions path.
Print Assumptions closed_arrows.
Print Assumptions typed_ladd.
Print Assumptions typed_many.
Print Assumptions typed.
