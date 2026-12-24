(** A scheduled block can introduce an opaque family. Even when a
    schedule admits definitions and reorderings, a newly listed
    constant whose name is absent from bare left sides was introduced
    as a constant, so its neutral application property survives. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity PullTrace PureMoreTransport PureMoreSchedule
  PureMoreTrace IndexedDecl IndexedHistory IndexedDelta IndexedExtension TwinHeadCore.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Name.
Variable n : name.
Definition bound E := exists ci, venv_constants E n = Some ci /\ uniform E n.
Record ready (P:Prop) E : Prop := {
  good : VEnvWF E;
  inj : DefEqInjectivity E;
  vars : variables E;
  saved : P -> bound E
}.

Lemma weaken P Q E : ready P E -> (Q -> P) -> ready Q E.
Proof. intros [w i v b] h. constructor;auto. Qed.

Lemma theory_head E F x y : SameTheory E F -> splits E x y -> splits F x y.
Proof.
  intros [toF toE] r W G p q u ctx eq.
  destruct (r W G p q u (theory_context toE ctx) (toE _ _ _ _ _ eq)) as [[T h] [U a]].
  split; eexists; [exact (toF _ _ _ _ _ h)|exact (toF _ _ _ _ _ a)].
Qed.

Lemma same P E F : ready P E -> VEnvWF F -> SameTheory E F ->
  (P -> forall ci, venv_constants E n = Some ci -> venv_constants F n = Some ci) ->
  ready P F.
Proof.
  intros [wf i v b] wf' both keep. constructor;[exact wf'| | |].
  - exact (same_theory_preserves wf wf' both i).
  - intros j k. exact (theory_head both (v j k)).
  - intro p. destruct (b p) as [ci [c h]]. exists ci. split; [exact (keep p _ c)|].
    intros us vs. exact (theory_head both (h us vs)).
Qed.

Lemma constant_step P E c ci F :
  ready P E -> VConstantWF E ci -> venv_add_const E c ci = Some F ->
  ready (c = n \/ P) F.
Proof.
  intros [wf i v b] ty add. constructor.
  - exact (ac_wf1 wf ty add).
  - exact (@DefEqInjectivity_add_const E c ci F wf i ty add).
  - intros j k. apply (through_constant wf ty add). intros idx d. exact (v j k).
  - intros [->|p].
    + exists ci. exact (conj (ac_const1 add) (fresh_head v wf ty add)).
    + destruct (b p) as [z [cB r]]. exists z. split.
      * exact (venv_ord_const (ac_ord add) cB).
      * intros us vs. apply (through_constant wf ty add). intros idx d. cbn [erase_c].
        destruct (name_eqb n c) eqn:q; [apply v|apply r].
Qed.

Lemma definition_step P E dv F : ready P E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  ready P (venv_add_defeq F (vdef_to_defeq dv)).
Proof.
  intros [wf i v b] ty add. constructor.
  - exact (ad_wf2 wf ty add).
  - exact (DefEqInjectivity_add_def wf i ty add).
  - intros j k. apply (through_definition wf i ty add). exact (v j k).
  - intro p. destruct (b p) as [z [cB r]]. exists z. split.
    + exact (venv_ord_const (ad_ord add) cB).
    + intros us vs. apply (through_definition wf i ty add).
      cbn [vunfold_const]. destruct (name_eqb n (vdv_name dv)) eqn:q; [|apply r].
      apply name_eqb_eq in q. rewrite q,(ad_none add) in cB. discriminate.
Qed.

Theorem indexed P E F w U v :
  ready P E -> vlevel_wf U v -> venv_add_induct E (decl w U v) = Some F ->
  ready P F.
Proof.
  intros st legal add.
  destruct (extension (good st) legal add) as [step [[H [[M [N [b [c d]]]] both]] _]].
  inversion b; subst. inversion c; subst. inversion d; subst.
  eapply same; [|exact (proj1 (VDeclWF_wf (good st) step))|exact both|].
  - eapply definition_step;[|eassumption|eassumption].
    eapply weaken; [eapply constant_step; [|eassumption|eassumption]|].
    + eapply constant_step; [exact st|eassumption|eassumption].
    + auto.
  - intros p ci k. apply (proj2 (added_constants (adds_induct add)
      (Build_VConstVal ci n))). right.
    destruct (saved st p) as [z [z' _]].
    destruct (VDeclWF_wf (good st) b) as [wm ob].
    destruct (VDeclWF_wf wm c) as [wn oc].
    destruct (VDeclWF_wf wn d) as [_ od].
    pose proof (venv_ord_const od (venv_ord_const oc (venv_ord_const ob z'))) as k'. rewrite k in k'. injection k' as ->. exact z'.
Qed.

Definition introduced cs ds :=
  (exists cv, In cv cs /\ vcv_name cv = n) /\
  forall df us, In df ds -> vdf_lhs df <> VConst n us.

Lemma schedule_build E cs ds :
  Schedule E cs ds -> forall P, ready P E ->
  exists F, ready (introduced cs ds \/ P) F /\ Adds E F cs ds.
Proof.
  induction 1 as [E |E M c cs ds ty add _ ih
    |E M dv cs ds val add _ ih |E d cs ds known _ ih
    |E cs ds cs' ds' sameC sameD _ ih]; intros P st.
  - exists E. split; [|apply adds_nil]. eapply weaken; [exact st|].
    intros [[[cv [[] _]] _]|p]; exact p.
  - destruct (ih _ (constant_step st ty add)) as [F [h a]].
    exists F. split;[|exact (adds_trans (adds_const add) a)].
    eapply weaken;[exact h|]. intros [[[cv [[<-|inCs] eq]] no]|p];auto.
    left. split;[now exists cv|assumption].
  - destruct (ih _ (definition_step st val add)) as [F [h a]].
    exists F. split;[|exact (adds_trans (@adds_const E M (vdv_const dv) add)
      (adds_trans (adds_rules M [vdef_to_defeq dv]) a))].
    eapply weaken;[exact h|]. intros [[[cv [[<-|inCs] eq]] no]|p];[| |auto].
    + exfalso. apply (no (vdef_to_defeq dv) (vlevel_params (vdv_uvars dv))
        (or_introl eq_refl)). rewrite <-eq. reflexivity.
    + left. split;[now exists cv|]. intros df us hit. exact (no df us (or_intror hit)).
  - assert (one : forall j, In j [d] -> Derivable E j).
    { intros j [<-|[]]. exact known. }
    destruct (proj2 (@conservative_rules E [d] (good st)) one) as [wf both].
    destruct (ih _ (same st wf both (fun _ _ e => e))) as [F [h a]].
    exists F. split;[|exact (adds_trans (adds_rules E [d]) a)].
    eapply weaken;[exact h|]. intros [[yes no]|p];[|auto].
    left. split;[exact yes|]. intros df us hit. exact (no df us (or_intror hit)).
  - destruct (ih _ st) as [F [h [c d]]].
    exists F. split.
    + eapply weaken;[exact h|]. intros [[[cv [mem eq]] no]|p];[|auto]. left. split.
      * exists cv. rewrite sameC. auto.
      * intros df us hit. apply no. now apply sameD.
    + constructor.
      * intro x. rewrite <- sameC. apply c.
      * intro x. rewrite <- sameD. apply d.
Qed.

Lemma scheduled P E F cs ds :
  ready P E -> VEnvWF F -> Adds E F cs ds -> Schedule E cs ds ->
  ready (introduced cs ds \/ P) F.
Proof.
  intros st wf target plan.
  destruct (schedule_build plan st) as [H [h a]].
  exact (same h wf (adds_theory a target) (fun _ _ c => venv_ord_const (adds_order a target) c)).
Qed.
End Name.

Print Assumptions weaken.
Print Assumptions theory_head.
Print Assumptions same.
Print Assumptions constant_step.
Print Assumptions definition_step.
Print Assumptions indexed.
Print Assumptions schedule_build.
Print Assumptions scheduled.
