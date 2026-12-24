(** A plain output is a maximum of constants and shifted coordinates.
    Inputs may contain arbitrary imax. A positive imax guard at the
    origin makes that node a max everywhere. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.

Fixpoint plain (v:VLevel) :=
  match v with
  | VLZero | VLParam _ => true
  | VLSucc p => plain p
  | VLMax p q => plain p && plain q
  | VLIMax p q => (0 <? val [] q) && plain p && plain q
  end.

Lemma open_guard p q : 0 < val [] q ->
  forall xs, val xs (VLIMax p q) = Nat.max (val xs p) (val xs q).
Proof.
  intros a xs. assert (nz : val xs q <> 0) by (intro bad;apply zero in bad;lia).
  cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (val xs q);[lia|reflexivity].
Qed.

Lemma cap v xs h : (forall i, nth i xs 0 <= h) -> val xs v <= h + depth v.
Proof.
  intro c. induction v as [|v ih|p ih q jh|p ih q jh|j];cbn [depth vlevel_eval];try lia.
  unfold vlevel_imax_nat. destruct (val xs q);lia.
  specialize (c j). lia.
Qed.

Lemma at_origin v : val [] v <= depth v.
Proof. exact (@cap v [] 0 ltac:(intros [|i];reflexivity)). Qed.

Definition peaks U v := forall xs, val [] v < val xs v ->
  exists i t, i < U /\ t <= val [] v /\ val xs v = nth i xs 0 + t /\
    forall ys, nth i ys 0 + t <= val ys v.

Lemma peaks_max U p q v : peaks U p -> peaks U q ->
  (forall xs, val xs v = Nat.max (val xs p) (val xs q)) -> peaks U v.
Proof.
  intros l r e xs. rewrite !e. intro lt.
  destruct (Nat.le_gt_cases (val xs p) (val xs q)).
  - destruct (r xs ltac:(lia)) as (i & t & m & a & b & c).
    exists i,t. repeat split;try lia. intro ys. rewrite e. specialize (c ys). lia.
  - destruct (l xs ltac:(lia)) as (i & t & m & a & b & c).
    exists i,t. repeat split;try lia. intro ys. rewrite e. specialize (c ys). lia.
Qed.

Theorem peak U v : vlevel_wf U v -> plain v = true -> peaks U v.
Proof.
  induction v as [|v ih|p ih q jh|p ih q jh|j];cbn [vlevel_wf plain];intros w c.
  - intros xs. cbn. lia.
  - intros xs. cbn [vlevel_eval]. intro lt.
    destruct (ih w c xs ltac:(lia)) as (i & t & k & a & b & low).
    exists i,(S t). repeat split;try lia. intro ys. specialize (low ys). lia.
  - apply andb_true_iff in c as [l r].
    apply (@peaks_max U p q _ (ih (proj1 w) l) (jh (proj2 w) r)). reflexivity.
  - rewrite !andb_true_iff,Nat.ltb_lt in c. destruct c as [[pos l] r].
    apply (@peaks_max U p q _ (ih (proj1 w) l) (jh (proj2 w) r)). now apply open_guard.
  - intros xs _. exists j,0. cbn [vlevel_eval]. repeat split;lia.
Qed.

Lemma constant_support i h k v : 0 < h -> 0 < k ->
  (val (ray i h) v = 0 <-> val (ray i k) v = 0).
Proof.
  intros p q. split;apply vanish;intros j;rewrite !ray_at;destruct (j =? i);lia.
Qed.

Lemma project i v h k : 0 < h -> 0 < k ->
  val (ray i h) v <= val (ray i 1) v \/
  val (ray i h) v + k <= val (ray i k) v + h.
Proof.
  intros p q. induction v as [|v ih|a ih b jh|a ih b jh|j];cbn [vlevel_eval];try lia.
  - pose proof (constant_support i b p q).
    pose proof (constant_support i b p (le_n 1)).
    unfold vlevel_imax_nat.
    destruct (val (ray i h) b),(val (ray i k) b),(val (ray i 1) b);lia.
  - rewrite !ray_at. destruct (j =? i);lia.
Qed.

Lemma under U u i xs h : vlevel_wf U u -> h <= nth i xs 0 ->
  val (ray i h) u <= val xs u.
Proof.
  intros w c. apply (@mono U _ _ _ w). intros j _. rewrite ray_at.
  destruct (Nat.eqb_spec j i);subst;lia.
Qed.

Print Assumptions open_guard.
Print Assumptions cap.
Print Assumptions at_origin.
Print Assumptions peaks_max.
Print Assumptions peak.
Print Assumptions constant_support.
Print Assumptions project.
Print Assumptions under.
