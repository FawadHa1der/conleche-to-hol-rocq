(** At cut zero the only obstruction to an immediate unbounded
    transfer is a row that already crosses at the all-zero valuation.
    No syntactic depth bound is needed. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds SharedSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition ray i h := repeat 0 i ++ [h].

Lemma ray_at i h j : nth j (ray i h) 0 = if j =? i then h else 0.
Proof.
  unfold ray. revert j. induction i;intros [|j];try reflexivity.
  - destruct j;reflexivity.
  - apply IHi.
Qed.

Lemma vanish u xs ys :
  (forall j, nth j xs 0 = 0 -> nth j ys 0 = 0) -> val xs u = 0 -> val ys u = 0.
Proof.
  intro sub. induction u;cbn [vlevel_eval];try lia;try apply sub.
  unfold vlevel_imax_nat. destruct (val xs u2),(val ys u2);lia.
Qed.

Lemma source U v xs : vlevel_wf U v -> val [] v = 0 -> 0 < val xs v ->
  exists i, i < U /\ 0 < nth i xs 0 /\ forall ys, nth i ys 0 <= val ys v.
Proof.
  induction v as [|v ih|a ih b jh|a ih b jh|i];
    cbn [vlevel_wf vlevel_eval];intros wf z p;try lia.
  - destruct wf as [wa wb]. destruct (Nat.eq_dec (val xs a) 0).
    + destruct (jh wb ltac:(lia) ltac:(lia)) as [i [ok [pos all]]].
      exists i. split;[assumption|]. split;[assumption|]. intro ys. specialize (all ys). lia.
    + destruct (ih wa ltac:(lia) ltac:(lia)) as [i [ok [pos all]]].
      exists i. split;[assumption|]. split;[assumption|]. intro ys. specialize (all ys). lia.
  - unfold vlevel_imax_nat in *.
    assert (zero : val [] b = 0) by (destruct (val [] b);lia).
    assert (nz : 0 < val xs b) by (destruct (val xs b);lia).
    destruct (jh (proj2 wf) zero nz) as [i [ok [pos all]]].
    exists i. split;[assumption|]. split;[assumption|]. intro ys.
    specialize (all ys). destruct (val ys b);lia.
  - exists i. auto.
Qed.

Definition signal U u v := exists i, i < U /\ forall h,
  val (ray i h) u = 0 /\ h <= val (ray i h) v.

Theorem dichotomy U u v xs : vlevel_wf U v -> leap u v 0 xs ->
  leap u v 0 [] \/ signal U u v.
Proof.
  unfold leap. intros wf [lo hi].
  assert (zero : val [] u = 0).
  { eapply (@vanish u xs []);[intros [|j] _;reflexivity|lia]. }
  destruct (Nat.eq_dec (val [] v) 0) as [z|p];[right|left;lia].
  destruct (@source U v xs wf z hi) as [i [ok [pos all]]].
  exists i. split;[assumption|]. intro h. split.
  - apply (@vanish u xs);[|lia]. intros j a. rewrite ray_at. destruct (Nat.eqb_spec j i);subst;lia.
  - specialize (all (ray i h)). now rewrite ray_at,Nat.eqb_refl in all.
Qed.

Definition hit u v xs := (val xs u =? 0) && (0 <? val xs v).
Definition axes U := [] :: map (fun i => ray i 1) (seq 0 U).
Definition fires U u v := existsb (hit u v) (axes U).

Theorem decides U u v : vlevel_wf U v ->
  (fires U u v = true <-> exists xs, leap u v 0 xs).
Proof.
  intro wf. unfold fires. rewrite existsb_exists. split.
  - intros [xs [_ h]]. unfold hit in h. rewrite andb_true_iff,Nat.eqb_eq,Nat.ltb_lt in h.
    exists xs. unfold leap. lia.
  - intros [xs h]. destruct (@dichotomy U u v xs wf h) as [z|[i [lt all]]].
    + exists []. split;[now left|]. unfold leap in z. unfold hit.
      rewrite andb_true_iff,Nat.eqb_eq,Nat.ltb_lt. lia.
    + exists (ray i 1). split.
      * right. apply in_map_iff. exists i. rewrite in_seq. auto with arith.
      * unfold hit. rewrite andb_true_iff,Nat.eqb_eq,Nat.ltb_lt. apply all.
Qed.

Lemma cost U : length (axes U) = S U.
Proof. unfold axes. cbn [length]. now rewrite length_map,length_seq. Qed.

Example boundary : fires 1 VLZero (VLSucc VLZero) = true /\
  ~signal 1 VLZero (VLSucc VLZero).
Proof. split;[reflexivity|]. intros [i [_ all]]. exact (Nat.nle_succ_diag_l 1 (proj2 (all 2))). Qed.

Print Assumptions ray_at.
Print Assumptions vanish.
Print Assumptions source.
Print Assumptions dichotomy.
Print Assumptions decides.
Print Assumptions cost.
Print Assumptions boundary.
