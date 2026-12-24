(** Through ordinary declarations, schedules and replacement. A flag
    records whether the indexed family has already been installed. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity PullTrace PureMoreTransport PureMoreSchedule
  PureMoreTrace IndexedDecl IndexedHistory IndexedDelta IndexedExtension FamilyHead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition bound E := venv_constants E nameB = Some bSig /\ rigid E B.
Record ready (P:Prop) E : Prop := {
  good : VEnvWF E;
  inj : DefEqInjectivity E;
  vars : variables E;
  saved : P -> bound E
}.

Lemma weaken P Q E : ready P E -> (Q -> P) -> ready Q E.
Proof. intros [w i v b] h. constructor;auto. Qed.

Lemma theory_head E F x : SameTheory E F -> rigid E x -> rigid F x.
Proof.
  intros [toF toE] r W G p q u ctx eq.
  destruct (r W G p q u (theory_context toE ctx) (toE _ _ _ _ _ eq)) as [T h].
  exists T. exact (toF _ _ _ _ _ h).
Qed.

Lemma same P E F : ready P E -> VEnvWF F -> SameTheory E F ->
  (venv_constants E nameB = Some bSig -> venv_constants F nameB = Some bSig) ->
  ready P F.
Proof.
  intros [wf i v b] wf' both keep. constructor;[exact wf'| | |].
  - exact (same_theory_preserves wf wf' both i).
  - intro j. exact (theory_head both (v j)).
  - intro p. destruct (b p) as [c h]. exact (conj (keep c) (theory_head both h)).
Qed.

Lemma constant_step P E c ci F :
  ready P E -> VConstantWF E ci -> venv_add_const E c ci = Some F -> ready P F.
Proof.
  intros [wf i v b] ty add. constructor.
  - exact (ac_wf1 wf ty add).
  - exact (@DefEqInjectivity_add_const E c ci F wf i ty add).
  - intro j. apply (through_constant wf ty add). intros idx d. exact (v j).
  - intro p. destruct (b p) as [cB r]. split.
    + exact (venv_ord_const (ac_ord add) cB).
    + apply (keep_head wf ty add); [|exact r].
      intro eq. rewrite eq,(ac_none add) in cB. discriminate.
Qed.

Lemma definition_step P E dv F : ready P E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  ready P (venv_add_defeq F (vdef_to_defeq dv)).
Proof.
  intros [wf i v b] ty add. constructor.
  - exact (ad_wf2 wf ty add).
  - exact (DefEqInjectivity_add_def wf i ty add).
  - intro j. apply (through_definition wf i ty add). exact (v j).
  - intro p. destruct (b p) as [cB r]. split.
    + exact (venv_ord_const (ad_ord add) cB).
    + apply (keep_definition wf i ty add); [|exact r].
      intro eq. rewrite eq,(ad_none add) in cB. discriminate.
Qed.

Lemma install P E F : ready P E -> VConstantWF E bSig ->
  venv_add_const E nameB bSig = Some F -> ready True F.
Proof.
  intros st ty add. destruct (constant_step st ty add) as [w i v b].
  constructor;[exact w|exact i|exact v|].
  intros _. exact (conj (ac_const1 add)
    (@fresh_head E nameB bSig F (vars st) (good st) ty add [])).
Qed.

Theorem indexed P E F w U v :
  ready P E -> vlevel_wf U v -> venv_add_induct E (decl w U v) = Some F ->
  ready True F.
Proof.
  intros st legal add.
  destruct (extension (good st) legal add) as [step [[H [[M [N [b [c d]]]] both]] _]].
  inversion b; subst. inversion c; subst. inversion d; subst.
  eapply same; [|exact (proj1 (VDeclWF_wf (good st) step))|exact both|].
  - eapply definition_step;[|eassumption|eassumption].
    eapply constant_step;[|eassumption|eassumption].
    exact (@install P E M st ltac:(assumption) ltac:(assumption)).
  - intros _. apply (proj2 (added_constants (adds_induct add)
      (Build_VConstVal bSig nameB))). left. now left.
Qed.

Lemma schedule_build P E cs ds :
  Schedule E cs ds -> ready P E ->
  exists F, ready P F /\ Adds E F cs ds.
Proof.
  induction 1 as [E |E M c cs ds ty add _ ih
    |E M dv cs ds val add _ ih |E d cs ds known _ ih
    |E cs ds cs' ds' sameC sameD _ ih]; intro st.
  - exists E. exact (conj st (adds_nil E)).
  - destruct (ih (constant_step st ty add)) as [F [h a]].
    exists F. exact (conj h (adds_trans (adds_const add) a)).
  - destruct (ih (definition_step st val add)) as [F [h a]].
    exists F. split;[assumption|]. exact (adds_trans (@adds_const E M (vdv_const dv) add)
      (adds_trans (adds_rules M [vdef_to_defeq dv]) a)).
  - assert (one : forall j, In j [d] -> Derivable E j).
    { intros j [<-|[]]. exact known. }
    destruct (proj2 (@conservative_rules E [d] (good st)) one) as [wf both].
    destruct (ih (same st wf both (fun e => e))) as [F [h a]].
    exists F. exact (conj h (adds_trans (adds_rules E [d]) a)).
  - destruct (ih st) as [F [h [c d]]].
    exists F. split;[exact h|]. constructor.
    + intro x. rewrite <- sameC. apply c.
    + intro x. rewrite <- sameD. apply d.
Qed.

Lemma scheduled P E F cs ds :
  ready P E -> VEnvWF F -> Adds E F cs ds -> Schedule E cs ds -> ready P F.
Proof.
  intros st wf target plan.
  destruct (schedule_build plan st) as [H [h a]].
  exact (same h wf (adds_theory a target) (fun c => venv_ord_const (adds_order a target) c)).
Qed.

Theorem supported_step P E d F :
  ready P E -> VDeclWF E d F -> Scheduled E d -> ready P F.
Proof.
  intros st step plan. pose proof (proj1 (VDeclWF_wf (good st) step)) as wf.
  destruct step; cbn [Scheduled] in plan.
  - exact (constant_step st H H0).
  - exact (definition_step st H H0).
  - exact (scheduled st wf (adds_mutual H0) plan).
  - exact (constant_step st (VDefValWF_to_VConstantWF (good st) H) H0).
  - exact st.
  - exact (scheduled st wf (adds_quot H0) plan).
  - exact (scheduled st wf (adds_induct H0) plan).
Qed.

Print Assumptions weaken.
Print Assumptions theory_head.
Print Assumptions same.
Print Assumptions constant_step.
Print Assumptions definition_step.
Print Assumptions install.
Print Assumptions indexed.
Print Assumptions schedule_build.
Print Assumptions scheduled.
Print Assumptions supported_step.
