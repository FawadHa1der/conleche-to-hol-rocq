(** One input scan per row suffices for one selector query.
    A reachable escape gives a run, so after checking unreachable
    escapes it suffices to pick one mode for all reachable rows. *)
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
From Joint Require Import BlindRow.

Definition sweep (J:ranks) (K:width) (rs:list entry) near escape :=
  let b := frontier J rs in
  existsb (fun p =>
    let u := J (fst p) in
    if Bool.eqb (val [] u <=? b) near then scan escape (S (K (fst p))) b u (snd p)
    else false) rs.

Definition total_test J K rs :=
  sweep J K rs true (negb (sweep J K rs false true)).

Definition answer J K rs w :=
  match ceiling w with
  | Some k => (k <=? frontier J rs) || sweep J K rs true false
  | None => total_test J K rs
  end.

Definition certify (K:width) (rs:list entry) :=
  forallb (fun p => run (blind (S (K (fst p)))) (snd p)) rs.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let F := frontier J rs.

Lemma regular_iff : certify K rs = true <-> regular K rs.
Proof.
  unfold certify. rewrite forallb_forall. split.
  - intros all n v m. specialize (all (n,v) m). cbn [fst snd] in all.
    pose proof (proj2 (proj2 ok n v m)) as wf. rewrite (correct wf) in all.
    exact (proj1 (detect wf) all).
  - intros reg [n v] m. cbn [fst snd]. pose proof (proj2 (proj2 ok n v m)) as wf.
    rewrite (correct wf). exact (proj2 (detect wf) (reg n v m)).
Qed.

Lemma escape_test near :
  sweep J K rs near true = true <->
  exists n v, In (n,v) rs /\ (val [] (J n) <=? F) = near /\
    exitb (S (K n)) (J n) v = true.
Proof.
  unfold sweep. rewrite existsb_exists. fold F. split.
  - intros [[n v] [m hit]]. cbn [fst snd] in hit.
    destruct (Bool.eqb _ _) eqn:eq;[|discriminate]. rewrite Bool.eqb_true_iff in eq.
    rewrite exits in hit. now exists n,v.
  - intros (n & v & m & flag & yes). exists (n,v). split;[exact m|].
    cbn [fst snd]. rewrite flag,Bool.eqb_reflx,exits. exact yes.
Qed.

Lemma escape_split :
  possible J K rs = true <->
  sweep J K rs false true = true \/ sweep J K rs true true = true.
Proof.
  rewrite !escape_test. unfold possible. rewrite existsb_exists. split.
  - intros [[n v] [m y]]. cbn [fst snd] in y.
    destruct (val [] (J n) <=? F) eqn:q;[right|left];now exists n,v.
  - intros [(n & v & m & _ & y)|(n & v & m & _ & y)];now exists (n,v).
Qed.

Hypothesis reg : regular K rs.

Theorem run_test : sweep J K rs true false = runs J K rs.
Proof.
  apply eq_true_iff_eq. rewrite <- (start_exact ok reg).
  unfold sweep. rewrite existsb_exists. fold F. split.
  - intros [[n v] [m y]]. cbn [fst snd] in y. destruct (val [] (J n) <=? F) eqn:l;[|discriminate].
    apply Nat.leb_le in l. destruct (proj2 ok n v m) as [a b].
    pose proof (proj2 (frontier_spec J rs) n v m) as neg. unfold leap in neg. fold F in neg.
    destruct (proj1 (@crossing (S (K n)) F (J n) v a b (reg m) ltac:(lia)) y) as [xs h].
    now exists n,v,xs.
  - intros (n & v & xs & m & hit). exists (n,v). split;[exact m|].
    cbn [fst snd]. destruct (proj2 ok n v m) as [a b].
    pose proof (proj2 (frontier_spec J rs) n v m) as neg. unfold leap in neg. fold F in neg.
    assert (l : val [] (J n) <= F).
    { eapply Nat.le_trans;[|exact (proj1 hit)].
      apply (@mono _ _ _ _ a). intros [|i] _;apply Nat.le_0_l. }
    rewrite (proj2 (Nat.leb_le _ _) l).
    apply (proj2 (@crossing (S (K n)) F (J n) v a b (reg m) ltac:(lia))). now exists xs.
Qed.

Theorem total : collapsed (world J K rs) <-> total_test J K rs = true.
Proof.
  unfold total_test. destruct (sweep J K rs false true) eqn:distant.
  - cbn [negb]. rewrite run_test,(AxisPrefixSpectrum.total ok reg),escape_split. tauto.
  - cbn [negb]. split.
    + rewrite (AxisPrefixSpectrum.total ok reg),escape_split,distant. intuition discriminate.
    + rewrite escape_test. intros (n & v & m & le & e).
      apply Nat.leb_le in le. apply (@trigger J K rs ok n v m e).
      apply (proj2 (AxisPrefixSpectrum.rank ok reg _)). now left.
Qed.

Theorem spectrum W w : vlevel_wf W w ->
  (equal_selectors (world J K rs) W w <-> answer J K rs w = true).
Proof.
  intro wf. rewrite (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace ok)) wf).
  unfold answer. destruct (ceiling w) as [k|];[|exact total].
  rewrite orb_true_iff,Nat.leb_le,run_test. exact (AxisPrefixSpectrum.rank ok reg _).
Qed.
End Block.

Theorem checked J K rs W w : valid J K rs -> vlevel_wf W w ->
  ((regular K rs /\ equal_selectors (world J K rs) W w) <->
     (certify K rs && answer J K rs w) = true).
Proof.
  intros ok wf. rewrite andb_true_iff,(regular_iff ok). split;intros [reg h];split;auto.
  - exact (proj1 (spectrum ok reg wf) h).
  - exact (proj2 (spectrum ok reg wf) h).
Qed.

Print Assumptions regular_iff.
Print Assumptions escape_test.
Print Assumptions escape_split.
Print Assumptions run_test.
Print Assumptions total.
Print Assumptions spectrum.
Print Assumptions checked.
