(* SPDX-License-Identifier: Apache-2.0
   Heterogeneous LeanPort traces with exact DefEqInjectivity.

   The constructors are stock VDeclWF steps, including definitions after
   arbitrary certified rules. Equations can be delayed and evaluated by a
   Schedule. Proof-valued rules need no cancellation argument or syntactic
   purity, just proposition-valued types at the stated stage.

   We do not assume a quotient extension theorem. A quotient step requires
   its own schedule certificate; none is supplied here. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Quotient SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import PullTrace PureMoreTransport PureMoreSchedule Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition quot_constants : list VConstVal :=
  [{| vcv_name:=q_name; vcv_const:=quotConst |};
   {| vcv_name:=q_mk_name; vcv_const:=quotMkConst |};
   {| vcv_name:=q_lift_name; vcv_const:=quotLiftConst |};
   {| vcv_name:=q_ind_name; vcv_const:=quotIndConst |}].

Definition Scheduled (E : VEnv) (d : VDecl) : Prop :=
  match d with
  | VDMutualDef ds =>
      Schedule E (map vdv_const ds) (map vdef_to_defeq ds)
  | VDInduct i =>
      Schedule E (ind_all_consts i) (vid_iotas i)
  | VDQuot => Schedule E quot_constants [quotDefEq]
  | _ => True
  end.

Lemma adds_quot E F :
  venv_add_quot E = Some F -> Adds E F quot_constants [quotDefEq].
Proof.
  intro h. destruct (addQuot_decomp h)
    as (M & N & P & Q & a & b & c & d & ->).
  refine (adds_trans (cs := quot_constants) (ds := []) _ (adds_rules Q [quotDefEq])).
  apply adds_constants. cbn [quot_constants venv_add_const_vals vcv_name vcv_const].
  now rewrite a, b, c, d.
Qed.

Lemma adds_induct E i F :
  venv_add_induct E i = Some F -> Adds E F (ind_all_consts i) (vid_iotas i).
Proof.
  unfold venv_add_induct. intro h.
  destruct (venv_add_const_vals E (ind_type_consts i)) as [M|] eqn:a; [|discriminate].
  destruct (venv_add_const_vals M (ind_ctor_consts i)) as [N|] eqn:b; [|discriminate].
  destruct (venv_add_const_vals N (vid_recs i)) as [P|] eqn:c; [|discriminate].
  inversion h; subst. pose proof (adds_trans (adds_constants a)
    (adds_trans (adds_constants b) (adds_constants c))) as cs.
  pose proof (adds_trans cs (adds_rules P (vid_iotas i))) as all.
  rewrite app_nil_r in all. exact all.
Qed.

Lemma adds_mutual E ds M :
  venv_add_consts E ds = Some M ->
  Adds E (venv_add_defeqs M ds) (map vdv_const ds) (map vdef_to_defeq ds).
Proof.
  intro h. unfold venv_add_consts in h.
  pose proof (adds_trans (adds_constants h) (adds_rules M (map vdef_to_defeq ds))) as all.
  now rewrite app_nil_r in all.
Qed.

Theorem scheduled_declaration E d F :
  VEnvWF E -> DefEqInjectivity E -> VDeclWF E d F ->
  Scheduled E d -> DefEqInjectivity F.
Proof.
  intros wf inj step plan. pose proof (proj1 (VDeclWF_wf wf step)) as wf'.
  destruct step; cbn [Scheduled] in plan.
  - exact (@DefEqInjectivity_add_const _ _ _ _ wf inj H H0).
  - exact (DefEqInjectivity_add_def wf inj H H0).
  - exact (scheduled_extension wf wf' (adds_mutual H0) plan inj).
  - exact (@DefEqInjectivity_add_const _ _ _ _ wf inj
            (VDefValWF_to_VConstantWF wf H) H0).
  - exact inj.
  - exact (scheduled_extension wf wf' (adds_quot H0) plan inj).
  - exact (scheduled_extension wf wf' (adds_induct H0) plan inj).
Qed.

Definition ProofEquations (E : VEnv) (d : VDecl) : Prop :=
  match d with
  | VDInduct i =>
      forall M N P,
        venv_add_const_vals E (ind_type_consts i) = Some M ->
        venv_add_const_vals M (ind_ctor_consts i) = Some N ->
        venv_add_const_vals N (vid_recs i) = Some P ->
        forall df, In df (vid_iotas i) -> ProofRule P df
  | VDMutualDef ds =>
      forall M, venv_add_consts E ds = Some M ->
        forall dv, In dv ds -> ProofRule M (vdef_to_defeq dv)
  | _ => True
  end.

Definition NonQuot (d : VDecl) : bool :=
  match d with VDQuot => false | _ => true end.

Lemma proof_equations_ok E d F :
  VEnvWF E -> VDeclWF E d F -> ProofEquations E d -> EquationsOK E d.
Proof.
  intros wf step. destruct step; try exact (fun _ => I).
  - intros pr M add dv hd.
    pose proof (proj1 (venv_add_consts_wf wf H H0)) as good.
    pose proof (pr M add dv hd) as p. rewrite H0 in add.
    inversion add; subst. apply proof_rule_known; [|exact p].
    exact (VDefValWF_to_VDefEqWF good (venv_add_consts_constants H0 hd) (H1 _ hd)).
  - intros pr M N P a b c df hd.
    exact (proof_rule_known (vid_wf_iotas H a b c hd) (pr M N P a b c df hd)).
Qed.

Lemma derivable_schedule E d F :
  VDeclWF E d F -> NonQuot d = true -> EquationsOK E d -> Scheduled E d.
Proof.
  intros step ok known. destruct step; try exact I; try discriminate.
  - cbn [Scheduled]. rewrite <- (app_nil_r (map vdv_const cis)).
    eapply schedule_constants; [|exact H0|].
    + intros cv hc. apply in_map_iff in hc as [dv [<- hd]]. exact (H _ hd).
    + apply schedule_rules. intros df hd.
      apply in_map_iff in hd as [dv [<- hv]]. exact (known _ H0 _ hv).
  - unfold venv_add_induct in H0.
    destruct (venv_add_const_vals env (ind_type_consts decl)) as [M|] eqn:a; [|discriminate].
    destruct (venv_add_const_vals M (ind_ctor_consts decl)) as [N|] eqn:b; [|discriminate].
    destruct (venv_add_const_vals N (vid_recs decl)) as [P|] eqn:c; [|discriminate].
    cbn [Scheduled]. unfold ind_all_consts.
    eapply schedule_constants; [exact (vid_wf_types H)|exact a|].
    eapply schedule_constants; [exact (vid_wf_ctors H a)|exact b|].
    rewrite <- (app_nil_r (vid_recs decl)).
    eapply schedule_constants; [exact (vid_wf_recs H a b)|exact c|].
    apply schedule_rules. exact (known _ _ _ a b c).
Qed.

Inductive ScheduledTrace : list VDecl -> VEnv -> Prop :=
| staged_empty : ScheduledTrace [] venv_empty
| staged_step E d F ds :
    ScheduledTrace ds E -> VDeclWF E d F -> Scheduled E d ->
    ScheduledTrace (d :: ds) F.

Theorem staged_original ds E :
  ScheduledTrace ds E -> VEnvDeclsWF ds E.
Proof. induction 1; [constructor|eapply VEnvDeclsWF_decl; eassumption]. Qed.

Theorem staged_injectivity ds E :
  ScheduledTrace ds E -> DefEqInjectivity E.
Proof.
  induction 1 as [|E d F ds prev ih step plan].
  - exact empty_injectivity.
  - exact (scheduled_declaration (VEnvDeclsWF_to_VEnvWF (staged_original prev))
            ih step plan).
Qed.

Theorem staged_proof_step ds E d F :
  ScheduledTrace ds E -> VDeclWF E d F -> NonQuot d = true ->
  ProofEquations E d -> ScheduledTrace (d :: ds) F.
Proof.
  intros prev step nq proof. apply (staged_step prev step).
  exact (derivable_schedule step nq
    (proof_equations_ok (VEnvDeclsWF_to_VEnvWF (staged_original prev)) step proof)).
Qed.

Theorem staged_pull ds E :
  PullTrace ds E -> forallb NonQuot ds = true -> ScheduledTrace ds E.
Proof.
  induction 1 as [|E d F ds prev ih step ok]; intro nq; [constructor|].
  apply Bool.andb_true_iff in nq as [nd nr].
  exact (staged_step (ih nr) step (derivable_schedule step nd ok)).
Qed.

Theorem injectivity_without_new_rules ds E :
  VEnvDeclsWF ds E ->
  forallb no_fresh_equations ds = true -> forallb NonQuot ds = true ->
  DefEqInjectivity E.
Proof.
  intros wf none nq.
  exact (staged_injectivity (staged_pull (pull_checked_trace wf none) nq)).
Qed.

Print Assumptions scheduled_declaration.
Print Assumptions proof_equations_ok.
Print Assumptions derivable_schedule.
Print Assumptions staged_original.
Print Assumptions staged_injectivity.
Print Assumptions staged_proof_step.
Print Assumptions staged_pull.
Print Assumptions injectivity_without_new_rules.
