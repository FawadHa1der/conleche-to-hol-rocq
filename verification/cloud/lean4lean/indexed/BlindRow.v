(** Reuse the output probes of depth-free recognition. Each live
    coordinate requires one further evaluation of the input. *)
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
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.

Definition high_reply v i := val (ray i (high (val [] v))) v.
Definition active v i := high (val [] v) <=? high_reply v i.
Definition ask_height (escape : bool) b a v i :=
  if escape then S a else
  let c := val [] v in digit c c (S b) (high_reply v i).
Definition passes (escape : bool) b a v i r :=
  active v i && (r <=? if escape then a else b).
Definition scan (escape : bool) U b u v :=
  let a := val [] u in
  existsb (fun i => passes escape b a v i
    (val (ray i (ask_height escape b a v i)) u)) (seq 0 U).

Lemma active_live v i : active v i = live v i.
Proof.
  unfold active,high_reply. destruct (live v i) eqn:l.
  - pose proof (@dominates v i l (ray i (high (val [] v)))) as big.
    rewrite ray_at,Nat.eqb_refl in big. apply Nat.leb_le,big.
  - rewrite (@stationary v i l). apply Nat.leb_gt. unfold high. lia.
Qed.

Lemma ask_live U b a v i : vlevel_wf U v -> peaks U v -> i < U ->
  live v i = true -> ask_height false b a v i = S b - offset v i.
Proof.
  intros wf reg lt l. pose proof (proj2 (detect wf) reg) as yes.
  pose proof (@validated U v wf (or_intror yes)) as safe.
  unfold ask_height,high_reply. rewrite (@safe_digit U v i (S b) safe lt).
  unfold allowance. now rewrite l.
Qed.

Theorem exits U b u v : scan true U b u v = exitb U u v.
Proof.
  unfold scan,exitb. assert (ext : forall (f g:nat -> bool), (forall i, f i = g i) ->
    existsb f (seq 0 U) = existsb g (seq 0 U)).
  { intros f g e. induction (seq 0 U);[reflexivity|cbn;now rewrite e,IHl]. }
  apply ext.
  intro i. unfold passes,ask_height. rewrite active_live,andb_comm.
  destruct (live u i) eqn:l.
  - pose proof (@dominates u i l (ray i (S (val [] u)))) as big.
    rewrite ray_at,Nat.eqb_refl in big.
    rewrite (proj2 (Nat.leb_gt _ _) big). reflexivity.
  - rewrite (@stationary u i l),Nat.leb_refl. reflexivity.
Qed.

Theorem crossing U b u v : vlevel_wf U u -> vlevel_wf U v -> peaks U v -> val [] v <= b ->
  (scan false U b u v = true <-> exists xs, leap u v b xs).
Proof.
  intros wu wv reg hi. unfold scan. rewrite existsb_exists.
  split.
  - intros [i [m yes]]. apply in_seq in m. unfold passes in yes.
    rewrite active_live,andb_true_iff,Nat.leb_le in yes. destruct yes as [l good].
    rewrite (@ask_live U b _ v i wv reg ltac:(lia) l) in good.
    exists (ray i (S b - offset v i)). split;[exact good|].
    pose proof (@AxisPrefixDetect.lower U v i wv l (ray i (S b - offset v i))) as low.
    rewrite ray_at,Nat.eqb_refl in low. lia.
  - intros [xs [lo gt]].
    destruct (reg xs ltac:(lia)) as (i & t & m & _ & eq & all).
    destruct (@largest v i t all) as [l bound]. exists i. split;[apply in_seq;lia|].
    unfold passes. rewrite active_live,(@ask_live U b _ v i wv reg m l),l.
    apply andb_true_iff. split;[reflexivity|]. apply Nat.leb_le.
    eapply Nat.le_trans;[|exact lo]. apply (@under U _ _ _ _ wu). lia.
Qed.

Print Assumptions active_live.
Print Assumptions ask_live.
Print Assumptions exits.
Print Assumptions crossing.
