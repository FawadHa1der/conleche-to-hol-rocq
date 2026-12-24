(** After following origin steps, a single pass over the coordinates
    decides whether every numerical rank is available. The syntactic
    test plainb suffices. The proofs use only the semantic peaks property. *)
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

Definition plainb (rs:list entry) := forallb (fun p => plain (snd p)) rs.
Definition regular (K:width) (rs:list entry) :=
  forall n v, In (n,v) rs -> peaks (S (K n)) v.

Definition starts U u v b :=
  existsb (fun i => (val (ray i 1) u <=? b) && rises u v i) (seq 0 U).
Definition runs (J:ranks) (K:width) (rs:list entry) :=
  let b := frontier J rs in
  existsb (fun p => starts (S (K (fst p))) (J (fst p)) (snd p) b) rs.

Definition decide J K rs w :=
  match ceiling w with
  | Some k => (k <=? frontier J rs) || runs J K rs
  | None => runs J K rs && possible J K rs
  end.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let F := frontier J rs.

Theorem sufficient : plainb rs = true -> regular K rs.
Proof.
  unfold plainb. rewrite forallb_forall. intros all n v m.
  exact (@peak (S (K n)) v (proj2 (proj2 ok n v m)) (all (n,v) m)).
Qed.

Theorem origin_rank : at_number E F.
Proof. exact (proj2 (rank_exact ok _) (proj1 (frontier_spec J rs))). Qed.

Hypothesis reg : regular K rs.

Lemma runner : runs J K rs = true -> forall b, F <= b -> crosses J rs b.
Proof.
  unfold runs. rewrite existsb_exists. intros [[n v] [m y]] b le.
  unfold starts in y. apply existsb_exists in y as [i [_ e]].
  rewrite andb_true_iff,Nat.leb_le in e. cbn [fst snd] in e.
  destruct e as [a r]. fold F in a.
  destruct (@down_axis (S (K n)) (J n) v (proj1 (proj2 ok n v m)) (reg m)
    i b ltac:(lia) r) as [xs hit]. now exists n,v,xs.
Qed.

Theorem start_exact : crosses J rs F <-> runs J K rs = true.
Proof.
  split;[|intro r;apply (runner r);lia].
  intros (n & v & xs & m & l).
  destruct (proj1 (@interval (S (K n)) (J n) v (proj1 (proj2 ok n v m)) (reg m) F)
    (ex_intro _ xs l)) as [bad|(i & lt & a & r)].
  - exact (False_rect _ (proj2 (frontier_spec J rs) n v m bad)).
  - unfold runs. apply existsb_exists. exists (n,v). split;[assumption|].
    unfold starts. apply existsb_exists. exists i. split;[apply in_seq;cbn [fst];lia|].
    rewrite andb_true_iff,Nat.leb_le. now split.
Qed.

Theorem rank k : at_number E k <-> k <= F \/ runs J K rs = true.
Proof.
  unfold E. rewrite (rank_exact ok). split.
  - intro all. destruct (Nat.le_gt_cases k F);[now left|].
    right. apply start_exact,all. assumption.
  - intros known b lt. destruct (Nat.lt_ge_cases b F).
    + apply (proj1 (frontier_spec J rs));assumption.
    + destruct known as [bad|run];[lia|now apply runner].
Qed.

Theorem all_ranks : numerical E <-> runs J K rs = true.
Proof.
  unfold E. rewrite (numerical_exact (VEnvDeclsWF_to_VEnvWF (trace ok))).
  split.
  - intro all. destruct (proj1 (rank (S F)) (all _)) as [bad|r];[lia|assumption].
  - intros r k. now apply (proj2 (rank k));right.
Qed.

Theorem exit_test : escapes J rs <-> possible J K rs = true.
Proof.
  unfold possible. rewrite existsb_exists. split.
  - intros (n & v & xs & m & g). exists (n,v). split;[assumption|].
    apply (proj2 (@AxisPrefixRow.escape (S (K n)) (J n) v (reg m))). now exists xs.
  - intros [[n v] [m e]].
    destruct (proj1 (@AxisPrefixRow.escape (S (K n)) (J n) v (reg m)) e) as [xs g].
    now exists n,v,xs.
Qed.

Theorem total : collapsed E <-> runs J K rs = true /\ possible J K rs = true.
Proof.
  rewrite <-all_ranks,<-exit_test. unfold E.
  rewrite (collapse_exact ok),(numerical_iff ok),<-(escape_spec ok).
  apply andb_true_iff.
Qed.

Theorem spectrum W w : vlevel_wf W w ->
  (equal_selectors E W w <-> decide J K rs w = true).
Proof.
  intro wf. unfold E,decide. rewrite (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace ok)) wf).
  destruct (ceiling w) as [k|].
  - rewrite orb_true_iff,Nat.leb_le. apply rank.
  - rewrite andb_true_iff. apply total.
Qed.
End Block.

Print Assumptions sufficient.
Print Assumptions origin_rank.
Print Assumptions runner.
Print Assumptions start_exact.
Print Assumptions rank.
Print Assumptions all_ranks.
Print Assumptions exit_test.
Print Assumptions total.
Print Assumptions spectrum.
