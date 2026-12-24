(** Independent parameters cannot move a zero start. In the absence
    of free growth, unary sampling gives every upper bound. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded StratClosed Eventual ConstantGraph
  PromoteGraph LimitDecl FibreSound FibreBound FibreLevel JoinLevel MultiDecl
  FlexDecl FlexGraph FlexLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition samples (K:width) (rs:list entry) :=
  map (fun r => sample (K (fst r)) (snd r)) rs.
Definition peak K rs := combined (samples K rs).
Definition release (K:width) (rs:list entry) :=
  exists n v, In (n,v) rs /\ free (K n) v.
Definition total K rs := starts (peak K rs) /\ release K rs.

Lemma well K rs : vlevel_wf 1 (peak K rs).
Proof.
  apply combined_wf. apply Forall_forall. intros v h.
  apply in_map_iff in h. destruct h as [r [<- _]]. apply sample_wf.
Qed.

Lemma below K rs n v b :
  In (n,v) rs -> vlevel_eval [b] (sample (K n) v) <= vlevel_eval [b] (peak K rs).
Proof.
  intro m. apply member_le. unfold samples.
  apply in_map_iff. exists (n,v). now split.
Qed.

Lemma idle_track k v : vlevel_wf (S k) v -> vlevel_eval [0] (sample k v) = 0 ->
  follows (cut 0) k v.
Proof.
  intros w z u us _.
  destruct (Nat.lt_ge_cases 0 (vlevel_eval [] u)) as [gt|le].
  - left. exact (observes_cut gt).
  - right. intros A x y. unfold cut. apply u_thin.
    rewrite vlevel_inst_eval. cbn [map]. replace (vlevel_eval [] u) with 0 by lia.
    rewrite sample_eval in z. rewrite (stuck_zero w z). lia.
Qed.

Lemma capped_track k v b : ignores k v -> vlevel_eval [b] (sample k v) <= b ->
  follows (cut b) k v.
Proof.
  intros ig cap u us _.
  destruct (cut_tracks cap u) as [h|t]; [now left|right].
  unfold Graph.thin. rewrite (cut_ext b (uniform u us ig)). exact t.
Qed.

Lemma horizon_track k v : ignores k v -> follows Eventual.L k v.
Proof.
  intros ig u us _.
  destruct (eventual_tracks (sample_wf k v) u) as [h|t]; [now left|right].
  unfold Graph.thin. rewrite (eventual_ext (uniform u us ig)). exact t.
Qed.

Section Upper.
Context {K:width} {rs:list entry} (ok:valid K rs).
Let E := world K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma cutoff b :
  (forall n v, In (n,v) rs -> follows (cut b) (K n) v) ->
  forall j, at_number E j -> j <= b.
Proof.
  intros h j hit. destruct (Nat.lt_ge_cases b j) as [gt|le]; [|exact le].
  exfalso. refine (@separate (cut b) K rs ok (cut_sem b) (cut_ext b) h
    0 (strat_numeral j) _ hit).
  unfold cut. rewrite strat_numeral_eval. exact (observes_cut gt).
Qed.

Lemma idle_all : ~ starts (peak K rs) ->
  forall n v, In (n,v) rs -> follows (cut 0) (K n) v.
Proof.
  unfold starts. intros h n v m. apply (idle_track (proj2 ok n v m)).
  pose proof (below K 0 m). lia.
Qed.

Lemma no_release : ~ release K rs -> forall n v, In (n,v) rs -> ignores (K n) v.
Proof.
  intros no n v m. apply (freeze (proj2 ok n v m)).
  intro h. apply no. now exists n,v.
Qed.

Lemma idle_stop : ~ starts (peak K rs) -> forall j, at_number E j -> j <= 0.
Proof. intro h. exact (cutoff (idle_all h)). Qed.

Theorem upper : ~ total K rs -> forall j, at_number E j ->
  forall b, vlevel_eval [b] (peak K rs) <= b -> j <= b.
Proof.
  intros no j sj b cap. destruct (lt_dec 0 (vlevel_eval [0] (peak K rs))) as [pos|idle].
  - refine (cutoff (b:=b) _ sj). intros n v m.
    refine (capped_track (no_release (fun r => no (conj pos r)) m) _).
    exact (Nat.le_trans _ _ _ (below K b m) cap).
  - exact (Nat.le_trans _ _ _ (idle_stop idle sj) (Nat.le_0_l b)).
Qed.

Theorem no_total : ~ total K rs -> ~ collapsed E.
Proof.
  intros no all. destruct (lt_dec 0 (vlevel_eval [0] (peak K rs))) as [pos|idle].
  - refine (@separate Eventual.L K rs ok hierarchy eventual_ext _ 1 a (high_input 0)
      (proj2 (@selector_spectrum E 1 a wf (le_n 1)) all)).
    intros n v m. apply (horizon_track (no_release (fun r => no (conj pos r)) m)).
  - assert (hit : at_number E 1).
    { exists (VSort VLZero). apply (proj2 (all _ [] _ _ _ I)). cbn. repeat split; lia. }
    exact (Nat.nle_succ_diag_l 0 (idle_stop idle hit)).
Qed.
End Upper.

Print Assumptions well.
Print Assumptions below.
Print Assumptions idle_track.
Print Assumptions capped_track.
Print Assumptions horizon_track.
Print Assumptions cutoff.
Print Assumptions idle_all.
Print Assumptions no_release.
Print Assumptions idle_stop.
Print Assumptions upper.
Print Assumptions no_total.
