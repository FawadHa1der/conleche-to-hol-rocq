(** Every row with a plain output contributes the origin interval
    and one upper tail per growing coordinate. Two heights suffice. *)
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
From Joint Require Import AxisPrefix.

Definition tall u v := S (S (Nat.max (depth u) (depth v))).
Definition rises u v i :=
  let H := tall u v in
  let y := val (ray i H) v in
  (H <=? y) && (val (ray i H) u <? y).

Lemma tall_bound u v i :
  val (ray i 1) u < tall u v /\ val [] v < tall u v /\ 0 < tall u v.
Proof.
  pose proof (@cap u (ray i 1) 1 ltac:(intros j;rewrite ray_at;destruct (j =? i);lia)).
  pose proof (AxisPrefix.at_origin v). unfold tall. lia.
Qed.

Section Row.
Context {U:nat} {u v:VLevel} (wu:vlevel_wf U u)
        (shape:peaks U v).
Local Abbreviation H := (tall u v).

Theorem up_axis xs b : leap u v b xs -> val [] v <= b ->
  exists i, i < U /\ val (ray i 1) u <= b /\ rises u v i = true.
Proof.
  intros [a c] d.
  destruct (@shape xs ltac:(lia)) as (i & t & lt & z & e & low).
  assert (pos : 0 < nth i xs 0) by lia.
  pose proof (@under U u i xs 1 wu pos) as base.
  exists i. split;[assumption|]. split;[lia|].
  specialize (low (ray i H)). rewrite ray_at,Nat.eqb_refl in low.
  pose proof (tall_bound u v i) as [cap [out hp]].
  pose proof (@project i u H (nth i xs 0) hp pos) as pr.
  pose proof (@under U u i xs (nth i xs 0) wu (le_n _)) as at_x.
  unfold rises. rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt. lia.
Qed.

Theorem down_axis i b : val (ray i 1) u <= b -> rises u v i = true ->
  exists xs, leap u v b xs.
Proof.
  intros start r. unfold rises in r. rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in r.
  pose proof (tall_bound u v i) as [cap [out hp]].
  destruct (Nat.lt_ge_cases b (val [] v)) as [small|big].
  - exists []. unfold leap. pose proof (@mono U u [] (ray i 1) wu
      ltac:(intros [|j] _;apply Nat.le_0_l)). lia.
  - destruct (@shape (ray i H) ltac:(lia)) as (j & t & lt & z & e & low).
    rewrite ray_at in e. destruct (Nat.eqb_spec j i) as [->|bad];[|lia].
    set (h := S b - t). assert (p : 0 < h) by (unfold h;lia).
    exists (ray i h). specialize (low (ray i h)). rewrite ray_at,Nat.eqb_refl in low.
    pose proof (@project i u h H p hp). unfold leap,h in *. lia.
Qed.

Theorem interval b :
  (exists xs, leap u v b xs) <->
  leap u v b [] \/ exists i, i < U /\ val (ray i 1) u <= b /\ rises u v i = true.
Proof.
  split.
  - intros [xs l]. destruct (Nat.lt_ge_cases b (val [] v)) as [small|big].
    + left. pose proof (@mono U u [] xs wu ltac:(intros [|j] _;apply Nat.le_0_l)).
      unfold leap in *. lia.
    + right. exact (up_axis l big).
  - intros [l|[i [_ [a c]]]];[now exists []|exact (down_axis a c)].
Qed.

Theorem escape : exitb U u v = true <-> exists xs, gap u v xs.
Proof.
  split.
  - intro e. destruct (@route U u v e) as [i [_ d]].
    exists (ray i (S (val [] u + depth v))). unfold gap.
    specialize (d (S (val [] u + depth v))). lia.
  - intros [xs g]. unfold gap in g.
    pose proof (AxisPrefix.at_origin v).
    destruct (@shape xs ltac:(lia)) as (i & t & lt & z & e & low).
    unfold exitb. apply existsb_exists. exists i. split;[apply in_seq;lia|].
    rewrite andb_true_iff,negb_true_iff,live_exact. split.
    + destruct (live u i) eqn:m;[pose proof (@dominates u i m xs);lia|reflexivity].
    + intro ys. specialize (low ys). lia.
Qed.
End Row.

Print Assumptions tall_bound.
Print Assumptions up_axis.
Print Assumptions down_axis.
Print Assumptions interval.
Print Assumptions escape.
