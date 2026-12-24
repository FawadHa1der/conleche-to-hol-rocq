(** Exact recognition of the semantic peaks property, allowing
    arbitrary imax. Two extra valuations suffice once the largest
    globally valid offsets on the axes have been found. *)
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
From Joint Require Import AxisPrefixRow.
From Joint Require Import AxisPrefixOrigin.
From Joint Require Import AxisPrefixSpectrum.
From Joint Require Import AxisPrefixExamples.

Definition height v := tall v v.
Definition offset v i :=
  Nat.min (val [] v) (val (ray i (height v)) v - height v).

Lemma lower U v i : vlevel_wf U v -> live v i = true ->
  forall xs, nth i xs 0 + offset v i <= val xs v.
Proof.
  intros wf a xs. unfold offset.
  destruct (Nat.eq_dec (nth i xs 0) 0) as [z|nz].
  - pose proof (@mono U v [] xs wf ltac:(intros [|i'] _;apply Nat.le_0_l)). lia.
  - destruct (tall_bound v v i) as [cap [out pos]]. fold (height v) in cap,out,pos.
    pose proof (@dominates v i a (ray i (height v))) as hi.
    rewrite ray_at,Nat.eqb_refl in hi.
    pose proof (@project i v (height v) (nth i xs 0) pos ltac:(lia)).
    pose proof (@under U v i xs (nth i xs 0) wf (le_n _)). lia.
Qed.

Lemma largest v i t :
  (forall ys, nth i ys 0 + t <= val ys v) ->
  live v i = true /\ t <= offset v i.
Proof.
  intro all. split.
  - apply live_exact. intro xs. specialize (all xs). lia.
  - pose proof (all []) as z. specialize (all (ray i (height v))).
    rewrite ray_at,Nat.eqb_refl in all. unfold offset. lia.
Qed.

Definition allowance v b i := if live v i then b - offset v i else S b.
Definition board U v b := map (allowance v b) (seq 0 U).
Definition fits U v b := val (board U v b) v <=? b.
Definition recognize U v := fits U v (val [] v) && fits U v (S (val [] v)).

Lemma entry_at U v b i : i < U ->
  nth i (board U v b) 0 = allowance v b i.
Proof.
  intro lt. unfold board. set (f := allowance v b).
  assert (a : i < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  now rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption.
Qed.

Lemma necessary U v : peaks U v -> forall b, val [] v <= b -> fits U v b = true.
Proof.
  intros p b le. unfold fits. apply Nat.leb_le,Nat.nlt_ge. intro gt.
  destruct (@p (board U v b) ltac:(lia)) as (i & t & lt & z & e & low).
  destruct (@largest v i t low) as [a c]. rewrite entry_at in e by assumption.
  unfold allowance in e. rewrite a in e. lia.
Qed.

Lemma lift_fit U v b d : vlevel_wf U v -> val [] v < b ->
  fits U v b = true -> fits U v (b+d) = true.
Proof.
  intros wf gt hit. unfold fits in *. apply Nat.leb_le in hit. apply Nat.leb_le.
  pose proof (raised d (board U v b) v) as r. cbv zeta in r.
  apply Nat.le_trans with (val (map (raise d) (board U v b)) v);[|lia].
  apply (@mono U _ _ _ wf). intros i m.
  rewrite map_zero by reflexivity. rewrite !entry_at by assumption.
  unfold allowance. destruct (live v i).
  - assert (nz : 0 < b - offset v i) by (unfold offset;lia).
    unfold raise. destruct (b - offset v i) eqn:e;lia.
  - cbn [raise]. lia.
Qed.

Theorem all_fit U v : vlevel_wf U v -> recognize U v = true ->
  forall b, val [] v <= b -> fits U v b = true.
Proof.
  intros wf yes b le. unfold recognize in yes. apply andb_true_iff in yes as [a c].
  destruct (Nat.eq_dec (val [] v) b) as [<-|nz];[assumption|].
  replace b with (S (val [] v) + (b - S (val [] v))) by lia.
  apply (@lift_fit U v _ _ wf);[lia|assumption].
Qed.

Theorem detect U v : vlevel_wf U v -> (recognize U v = true <-> peaks U v).
Proof.
  intro wf. split.
  - intros yes xs lt.
    set (b := val xs v - 1). assert (le : val [] v <= b) by (unfold b;lia).
    set (beats := fun i => live v i && (b <? nth i xs 0 + offset v i)).
    destruct (existsb beats (seq 0 U)) eqn:hit.
    + apply existsb_exists in hit as [i [m h]]. apply in_seq in m.
      unfold beats in h. rewrite andb_true_iff,Nat.ltb_lt in h. destruct h as [a c].
      pose proof (@lower U v i wf a) as low. pose proof (low xs).
      exists i,(offset v i). split;[lia|]. split;[unfold offset;lia|].
      split;[unfold b in *;lia|exact low].
    + pose proof (@all_fit U v wf yes b le) as fit. unfold fits in fit. apply Nat.leb_le in fit.
      assert (sub : val (map (clip b) xs) v <= val (board U v b) v).
      { apply (@mono U _ _ _ wf). intros i m.
        rewrite entry_at by assumption. rewrite map_zero by reflexivity.
        assert (no : beats i <> true).
        { intro t. assert (y : existsb beats (seq 0 U) = true).
          { apply existsb_exists. exists i. split;[apply in_seq;lia|assumption]. }
          congruence. }
        unfold beats in no. unfold clip,allowance. destruct (live v i);[|lia].
        destruct (Nat.ltb_spec b (nth i xs 0 + offset v i));[contradiction no;reflexivity|lia]. }
      pose proof (clipped b xs v). unfold clip,b in *. lia.
  - intro p. apply andb_true_iff. split;apply (@necessary U v p);lia.
Qed.

Print Assumptions lower.
Print Assumptions largest.
Print Assumptions entry_at.
Print Assumptions necessary.
Print Assumptions lift_fit.
Print Assumptions all_fit.
Print Assumptions detect.
