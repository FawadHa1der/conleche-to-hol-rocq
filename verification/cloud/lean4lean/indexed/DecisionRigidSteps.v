(** Disjointness through the same conservative schedules used in
    TwinHeadSchedule. Track all environments, including stages before
    the name in question is installed. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity PullTrace PureMoreTransport PureMoreSchedule
  PureMoreTrace IndexedDecl IndexedHistory IndexedDelta IndexedExtension FamilyHead DecisionRigidBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Preserve.
Variable n : name.
Record ready E : Prop := {
  good : VEnvWF E;
  vars : forall i, disjoint E (VBVar i);
  family : undefined E n -> forall us, disjoint E (VConst n us)
}.

Lemma start : ready venv_empty.
Proof.
  constructor.
  - exact VEnvWF_empty.
  - intro i. exact (@neutral _ _ i (PatternParamsFor_empty empty_injectivity)).
  - intros _ us U G x A B ctx [T eq].
    destruct (VHasType_app_inv VEnvWF_empty ctx (VIsDefEq_refl_l eq)) as [C [D [ft _]]].
    destruct (VHasType_const_inv VEnvWF_empty ctx ft) as [ci [miss _]]. discriminate.
Qed.

Lemma back E F : ready E -> VEnvWF F -> IncludedTheory F E ->
  (undefined F n -> undefined E n) -> ready F.
Proof.
  intros [wf v h] wf' rev old. constructor;[assumption| |].
  - intro i. exact (theory rev (v i)).
  - intros free us. exact (theory rev (h (old free) us)).
Qed.

Lemma constant_step E c ci F :
  ready E -> VConstantWF E ci -> venv_add_const E c ci = Some F -> ready F.
Proof.
  intros [wf v h] ty add. constructor.
  - exact (ac_wf1 wf ty add).
  - intro i. apply (through_constant wf ty add). intros idx depth. exact (v i).
  - intros free us. apply (through_constant wf ty add). intros idx depth.
    cbn [erase_c]. destruct (name_eqb n c);[apply v|]. apply h.
    intros d ls hd. exact (free d ls (venv_ord_defeq (ac_ord add) hd)).
Qed.

Lemma definition_step E dv F : ready E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  ready (venv_add_defeq F (vdef_to_defeq dv)).
Proof.
  intros [wf v h] ty add. constructor.
  - exact (ad_wf2 wf ty add).
  - intro i. apply (through_definition wf ty add). exact (v i).
  - intros free us. apply (through_definition wf ty add).
    cbn [vunfold_const]. destruct (name_eqb n (vdv_name dv)) eqn:e.
    + apply name_eqb_eq in e. exfalso.
      apply (free (vdef_to_defeq dv) (vlevel_params (vdv_uvars dv)) (or_introl eq_refl)).
      now rewrite e.
    + apply h. intros d ls hd. exact (free d ls (venv_ord_defeq (ad_ord add) hd)).
Qed.

Lemma schedule_build E cs ds : Schedule E cs ds -> ready E ->
  exists F, ready F /\ Adds E F cs ds.
Proof.
  induction 1 as [E |E M c cs ds ty add _ ih
    |E M dv cs ds val add _ ih |E d cs ds known _ ih
    |E cs ds cs' ds' sameC sameD _ ih];intro st.
  - exists E. exact (conj st (adds_nil E)).
  - destruct (ih (constant_step st ty add)) as [F [h a]].
    exists F. exact (conj h (adds_trans (adds_const add) a)).
  - destruct (ih (definition_step st val add)) as [F [h a]].
    exists F. split;[exact h|]. exact (adds_trans (@adds_const E M (vdv_const dv) add)
      (adds_trans (adds_rules M [vdef_to_defeq dv]) a)).
  - assert (one : forall j, In j [d] -> Derivable E j).
    { intros j [<-|[]]. exact known. }
    destruct (proj2 (@conservative_rules E [d] (good st)) one) as [wf both].
    assert (old : undefined (venv_add_defeq E d) n -> undefined E n).
    { intros free j ls h. exact (free j ls (or_intror h)). }
    destruct (ih (back st wf (proj2 both) old)) as [F [h a]].
    exists F. exact (conj h (adds_trans (adds_rules E [d]) a)).
  - destruct (ih st) as [F [h [c d]]].
    exists F. split;[exact h|]. constructor.
    + intro x. rewrite <- sameC. apply c.
    + intro x. rewrite <- sameD. apply d.
Qed.

Lemma scheduled E F cs ds :
  ready E -> VEnvWF F -> Adds E F cs ds -> Schedule E cs ds -> ready F.
Proof.
  intros st wf target plan. destruct (schedule_build plan st) as [H [h a]].
  apply (back h wf (proj2 (adds_theory a target))).
  intros free d ls hit. exact (free d ls (venv_ord_defeq (adds_order a target) hit)).
Qed.

Lemma unchanged E c ci F j : venv_add_const E c ci = Some F ->
  venv_defeqs F j -> venv_defeqs E j.
Proof.
  unfold venv_add_const. destruct (venv_constants E c);[discriminate|].
  injection 1 as <-. auto.
Qed.

(** The ordinary presentation of the single-constructor recursor adds
    a bare definition. Its name must be excluded even when the actual
    block only lists an applied iota equation. *)
Theorem indexed E F w U v :
  n <> IndexedDecl.nameF -> ready E -> vlevel_wf U v ->
  venv_add_induct E (decl w U v) = Some F -> ready F.
Proof.
  intros neq st legal add.
  destruct (extension (good st) legal add) as [step [[H [[M [N [b [c d]]]] both]] _]].
  pose proof (proj1 (VDeclWF_wf (good st) step)) as wf.
  inversion b;subst. inversion c;subst. inversion d;subst.
  eapply back;[|exact wf|exact (proj2 both)|].
  - eapply definition_step;[|eassumption|eassumption].
    eapply constant_step;[|eassumption|eassumption].
    eapply constant_step;[exact st|eassumption|eassumption].
  - intros free j ls [-> |old].
    + intro bad. injection bad. intros. apply neq. symmetry. assumption.
    + apply free. apply (proj2 (added_rules (adds_induct add) j)). right.
      repeat match type of old with
      | venv_defeqs ?A _ => match goal with
        | e : venv_add_const _ _ _ = Some A |- _ => apply (unchanged e) in old
        end
      end. exact old.
Qed.
End Preserve.

Print Assumptions start.
Print Assumptions back.
Print Assumptions constant_step.
Print Assumptions definition_step.
Print Assumptions schedule_build.
Print Assumptions scheduled.
Print Assumptions unchanged.
Print Assumptions indexed.
