(** Sharp tests on the two faces. Here partial and full refer to
    marker support. They do not restrict the outside coordinates. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
From Joint Require GuardDrop GuardSignal GuardLimit GuardRay.

From Joint Require Import SignalRoute.

Definition partial h k u := exists xs,
  code h xs<>repeat true h /\ gap u (out h k) xs.
Definition complete h k u := exists xs,
  code h xs=repeat true h /\ gap u (out h k) xs.

Lemma missing h k i t : 0<h -> i<h+k -> (1<h \/ h<=i) ->
  code h (spike i t)<>repeat true h.
Proof.
  intros pos bound ok full. pose proof (proj1 (GuardLimit.full _ _) full) as live.
  pose proof (live 0 pos) as p. rewrite slot in p.
  destruct (Nat.eqb_spec 0 i) as [eq|ne];[|lia]. subst i.
  pose proof (live 1 ltac:(lia)) as q. rewrite slot in q. change (0<0) in q. lia.
Qed.

Lemma quiet_markers h k j t : 0<h -> j<k ->
  code h (line h k j t)<>repeat true h.
Proof.
  intros pos small full. pose proof (proj1 (GuardLimit.full _ _) full 0 pos) as p.
  rewrite side in p by assumption. destruct (Nat.eqb_spec 0 (h+j)),(Nat.eqb_spec 0 (h+k));lia.
Qed.

Theorem partial_iff h k u : 0<h -> val [] u=0 ->
  (partial h k u <->
    (exists i,i<h+k /\ (1<h \/ h<=i) /\ val (axis i) u=0) \/
    (exists j,j<k /\ route h k j u)).
Proof.
  intros pos origin. split.
  - intros [xs [miss diff]].
    destruct (find (fun i=>val (axis i) u=?0) (seq (if h=?1 then 1 else 0)
      (h+k-(if h=?1 then 1 else 0)))) as [i|] eqn:e.
    + apply find_some in e as [mem hit]. apply in_seq in mem. apply Nat.eqb_eq in hit.
      left. exists i. destruct (Nat.eqb_spec h 1);lia.
    + right. assert (low : forall i,i<h+k -> nth i xs 0<=val xs u).
      { intros i lt.
        destruct (le_dec (if h=?1 then 1 else 0) i) as [le|small].
        - apply (proj1 (@obligate u i origin)).
          pose proof (find_none _ _ e i ltac:(apply in_seq;lia)) as nz. apply Nat.eqb_neq in nz. lia.
        - destruct (Nat.eqb_spec h 1) as [->|ne];[|lia].
          destruct (Nat.eq_dec (nth i xs 0) 0) as [->|nz];[lia|].
          exfalso. apply miss,GuardLimit.full. intros j jl. replace j with i by lia. lia. }
      destruct (@needs h k u xs diff low) as [hi [full|live]];[contradiction|].
      destruct (@positive h k xs live) as [j [lt nonzero]]. exists j. split;[assumption|].
      exact (@to_side h k u xs j hi lt nonzero).
  - intros [[i [lt [miss zero]]]|[j [lt free]]].
    + exists (spike i (high h k 0)). split;[exact (@missing h k i _ pos lt miss)|].
      exact (@axis_gap h k u i lt zero).
    + exists (line h k j (high h k (val (line h k j 0) u))).
      split;[now apply quiet_markers|now apply line_gap].
Qed.

Lemma settled h k u : val [] u=0 -> ~axes h k u ->
  forall xs, gap u (out h k) xs -> val xs u<nth (h+k) xs 0.
Proof.
  intros zero all xs diff. refine (proj1 (@needs h k u xs diff _)).
  intros i lt. apply (proj1 (@obligate u i zero)).
  destruct (Nat.eq_dec (val (axis i) u) 0) as [hit|ne];[exfalso;apply all;now exists i|lia].
Qed.

Theorem full_settled h k u : val [] u=0 -> ~axes h k u ->
  (complete h k u <-> route h k k u).
Proof.
  intros zero all. split.
  - intros [xs [full diff]]. exact (@to_top h k u xs (@settled h k u zero all xs diff) full).
  - intro free. exists (line h k k (high h k (val (line h k k 0) u))).
    split;[|now apply line_gap]. apply GuardLimit.full. intros i lt. rewrite last,GuardSignal.blocks.
    destruct (Nat.ltb_spec i h);lia.
Qed.

(** If a singleton payment vanishes it does not follow that it
    vanishes on the full face. Retain all the markers at one,
    changing just the coordinate under test. *)
Definition fan h i t :=
  map (fun j=>if j=?i then t else if j<?h then 1 else 0)
    (seq 0 (S (Nat.max i h))).

Lemma value h i t j : nth j (fan h i t) 0=
  if j=?i then t else if j<?h then 1 else 0.
Proof.
  unfold fan. destruct (lt_dec j (S (Nat.max i h))) as [lt|ge].
  - assert (small : j<length (seq 0 (S (Nat.max i h)))) by now rewrite length_seq.
    set (f:=fun q:nat=>if q=?i then t else if q<?h then 1 else 0).
    assert (b : j<length (map f (seq 0 (S (Nat.max i h))))) by now rewrite length_map.
    rewrite (nth_indep _ _ (f 0) b),map_nth,seq_nth by assumption. reflexivity.
  - rewrite nth_overflow by (rewrite length_map,length_seq;lia).
    destruct (Nat.eqb_spec j i),(Nat.ltb_spec j h);lia.
Qed.

Lemma lit h i t : 0<t -> code h (fan h i t)=repeat true h.
Proof.
  intro pos. apply GuardLimit.full. intros j lt. rewrite value.
  destruct (Nat.eqb_spec j i),(Nat.ltb_spec j h);lia.
Qed.

Lemma expanded h k i t : i<h+k -> 0<t -> t<=val (fan h i t) (out h k).
Proof.
  intros lt pos. pose proof (@pays_axis h k i t lt).
  eapply Nat.le_trans;[exact H|]. apply GuardLimit.monotone.
  intro j. rewrite slot,value. destruct (j=?i),(j<?h);lia.
Qed.

Definition opens h i u :=
  let b:=val (fan h i 1) u in val (fan h i (S b)) u<=b.

Lemma flat h i u t : val (fan h i t) u<t ->
  forall n, val (fan h i n) u=val (fan h i 1) u.
Proof.
  intro lt. assert (sub : forall n, GuardSignal.covered (fan h i t) (fan h i n)).
  { intros n j. rewrite !value. destruct (j=?i);lia. }
  intro n. apply (@GuardSignal.locality u (fan h i t));[apply sub|apply sub|].
  intro j. rewrite !value. destruct (j=?i);lia.
Qed.

Theorem full_iff h k u :
  complete h k u <-> (exists i,i<h+k /\ opens h i u) \/ route h k k u.
Proof.
  split.
  - intros [xs [full diff]].
    destruct (find (fun i=>val xs u <? nth i xs 0) (seq 0 (h+k))) as [i|] eqn:f.
    + apply find_some in f as [mem lt]. apply in_seq in mem. apply Nat.ltb_lt in lt.
      left. exists i. split;[lia|].
      assert (le : val (fan h i (nth i xs 0)) u<=val xs u).
      { apply GuardLimit.monotone. intro j. rewrite value.
        destruct (Nat.eqb_spec j i) as [->|ne];[lia|].
        destruct (Nat.ltb_spec j h);[apply (proj1 (GuardLimit.full _ _) full);assumption|lia]. }
      unfold opens. cbv zeta. rewrite (@flat h i u (nth i xs 0) ltac:(lia)). lia.
    + right. apply (@to_top h k u xs);[|exact full].
      refine (proj1 (@needs h k u xs diff _)). intros i lt.
      apply Nat.ltb_ge. apply (find_none _ _ f i). apply in_seq;lia.
  - intros [[i [lt yes]]|free].
    + set (n:=high h k (val (fan h i 1) u)). exists (fan h i n).
      split;[apply lit;unfold n,high;lia|].
      unfold opens in yes. cbv zeta in yes. unfold gap.
      rewrite (@flat h i u (S (val (fan h i 1) u)) ltac:(lia) n).
      pose proof (@expanded h k i n lt ltac:(unfold n,high;lia)).
      unfold n,high in *. lia.
    + exists (line h k k (high h k (val (line h k k 0) u))).
      split;[|now apply line_gap]. apply GuardLimit.full. intros i lt. rewrite last,GuardSignal.blocks.
      destruct (Nat.ltb_spec i h);lia.
Qed.

Print Assumptions partial_iff.
Print Assumptions settled.
Print Assumptions full_settled.
Print Assumptions value.
Print Assumptions expanded.
Print Assumptions flat.
Print Assumptions full_iff.
