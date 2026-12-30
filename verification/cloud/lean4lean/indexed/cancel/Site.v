(** An arbitrary fixed target context for a relative PER model.
    The target implements an intensional observation of product heads.
    Only tagged heads of *types* are observed, never heads of proofs. *)
From Joint Require Export StratChain StratUnique.
From Cancel Require Export Rank Machine.
From Reach Require Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record Site := {
  arity : nat;
  target : list VExpr;
  values : list nat;
  site_wf : VCtxWF model arity target
}.

Definition eqw W := VIsDefEq model (arity W) (target W).
Definition sw W := SortedEq model (arity W) (target W).
Definition exten W A := SortedEq model (arity W) (A :: target W).
Definition evaluates W := vlevel_eval (values W).
Definition supp W A B j :=
  VCtxWF model (arity W) (A :: target W) /\
  exists u, VHasType model (arity W) (A :: target W) B (VSort u) /\
            evaluates W u = j.

Section Worlds.
Context {W : Site}.

Lemma supp_unique A B i j : supp W A B i -> supp W A B j -> i = j.
Proof.
  intros [G [u [H <-]]] [_ [v [K <-]]].
  exact (Rank.unique G H K (values W)).
Qed.

Lemma sw_convert A C x y : sw W A C -> (eqw W x y A <-> eqw W x y C).
Proof.
  intros [u H]. split; intros D.
  - exact (VDF_defeqDF H D).
  - exact (VDF_defeqDF (VDF_symm H) D).
Qed.

Lemma sw_extend A C B D : sw W A C -> exten W A B D -> exten W C B D.
Proof.
  intros [u H] [v L]. exists v.
  exact (VIsDefEq_defeqDF_l (VEnvWF_closed Retract.wf) H L).
Qed.

Lemma exten_trans A C B D F : sw W A C ->
  exten W A B D -> exten W C D F -> exten W A B F.
Proof.
  intros H K L. eapply Rank.compose.
  - split; [exact (site_wf W)|]. destruct H as [u X]; exists u.
    exact (VIsDefEq_refl_l X).
  - exact K.
  - eapply sw_extend; [destruct H as [u H]; exists u; exact (VDF_symm H)|exact L].
Qed.

Definition leads (W : Site) P Q := forall A B,
  Wh P (HPi A B) -> exists C D, Wh Q (HPi C D) /\ sw W A C /\ exten W A B D.
Definition tracks (W : Site) P Q :=
  leads W P Q /\ leads W Q P /\
  (Headless P <-> Headless Q) /\ tag (values W) P Q.

Lemma leads_trans P Q R : leads W P Q -> leads W Q R -> leads W P R.
Proof.
  intros H L A B X. destruct (H _ _ X) as [C [D [Y [K J]]]].
  destruct (L _ _ Y) as [E [F [Z [N M]]]].
  exists E, F. split; [exact Z|]. split.
  - exact (Rank.compose (site_wf W) K N).
  - exact (exten_trans K J M).
Qed.

Lemma tracks_trans P Q R : tracks W P Q -> tracks W Q R -> tracks W P R.
Proof.
  intros [H [H' [A B]]] [K [K' [C D]]].
  split; [exact (leads_trans H K)|].
  split; [exact (leads_trans K' H')|].
  split; [transitivity (Headless Q); assumption|eapply tag_trans; eauto].
Qed.

Lemma tracks_sym P Q : tracks W P Q -> tracks W Q P.
Proof.
  intros [H [K [A B]]].
  split; [exact K|]. split; [exact H|].
  split; [symmetry; exact A|apply tag_sym; exact B].
Qed.

Lemma leads_wh P Q P' Q' : Same P P' -> Same Q Q' ->
  leads W P Q -> leads W P' Q'.
Proof.
  intros H K M A B X. apply H in X.
  destruct (M _ _ X) as [C [D [L N]]].
  exists C, D. split; [apply K; exact L|exact N].
Qed.

Lemma headless_wh P Q : Same P Q -> (Headless P <-> Headless Q).
Proof.
  intros X. split; intros E h Y; apply (E h); apply X; exact Y.
Qed.

Lemma tracks_wh P P' Q Q' : Same P P' -> Same Q Q' ->
  tracks W P Q -> tracks W P' Q'.
Proof.
  intros H K [X [Y [A B]]]. split; [exact (leads_wh H K X)|].
  split; [exact (leads_wh K H Y)|]. split.
  - rewrite <- (headless_wh H), <- (headless_wh K). exact A.
  - eapply tag_trans; [apply tag_wh; exact (same_sym H)|].
    eapply tag_trans; [exact B|apply tag_wh; exact K].
Qed.

Lemma tracks_headless P Q : Headless P -> Headless Q -> tracks W P Q.
Proof.
  intros H K. split; [intros A B X; contradiction (H _ X)|].
  split; [intros A B Y; contradiction (K _ Y)|].
  split; [split; auto|apply tag_wh; intros h; split; intros X;
    [contradiction (H _ X)|contradiction (K _ X)]].
Qed.

Lemma tracks_sort u v : evaluates W u = evaluates W v ->
  tracks W (VSort u) (VSort v).
Proof.
  intros H. split; [intros A B X; inversion X|].
  split; [intros A B X; inversion X|].
  split; [split; intros X; exfalso; eapply X; constructor|apply tag_sort; exact H].
Qed.

Lemma tracks_pi A B C D : sw W A C -> exten W A B D ->
  tracks W (VForallE A B) (VForallE C D).
Proof.
  intros H K. split.
  - intros A' B' X. inversion X; subst. exists C,D; split; [constructor|auto].
  - split.
    + intros C' D' X. inversion X; subst. exists A,B; split; [constructor|].
      split; [apply sorted_sym; exact H|].
      apply sorted_sym. exact (sw_extend H K).
    + split; [split; intros X; exfalso; eapply X; constructor|apply tag_pi].
Qed.

End Worlds.

Print Assumptions supp_unique.
Print Assumptions sw_convert.
Print Assumptions sw_extend.
Print Assumptions exten_trans.
Print Assumptions leads_trans.
Print Assumptions tracks_trans.
Print Assumptions tracks_sym.
Print Assumptions leads_wh.
Print Assumptions headless_wh.
Print Assumptions tracks_wh.
Print Assumptions tracks_headless.
Print Assumptions tracks_sort.
Print Assumptions tracks_pi.
