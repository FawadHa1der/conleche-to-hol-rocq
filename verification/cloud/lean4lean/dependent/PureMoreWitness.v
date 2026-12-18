(* SPDX-License-Identifier: Apache-2.0
   A strict extension of syntactic VEnvPureWF. The two terms select
   opposite assumptions of P, parametrically in a universe and an extra
   arbitrary type. Both are normal forms. They agree by proof irrelevance
   even when the outer product is over a high universe. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import Syntax Quotient SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import TraceBoundary PullTrace PureMoreTransport
  PureMoreSchedule PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition choose_type :=
  VForallE (VSort (VLParam 0)) (VForallE (VSort VLZero)
    (VForallE (VBVar 0) (VForallE (VBVar 1) (VBVar 2)))).
Definition choose_proof (i : nat) :=
  VLam (VSort (VLParam 0)) (VLam (VSort VLZero)
    (VLam (VBVar 0) (VLam (VBVar 1) (VBVar i)))).
Definition choose_equation : VDefEq :=
  {| vdf_uvars:=1; vdf_lhs:=choose_proof 1; vdf_rhs:=choose_proof 0;
     vdf_type:=choose_type |}.

Lemma choose_prop E : ProofRule E choose_equation.
Proof.
  change (VHasType E 1 [] choose_type (VSort VLZero)).
  assert (tp : VHasType E 1 [] choose_type
    (VSort (VLIMax (VLSucc (VLParam 0)) (VLIMax (VLSucc VLZero)
      (VLIMax VLZero (VLIMax VLZero VLZero)))))).
  { unfold choose_type.
    eapply VDF_forallEDF; [apply VHasType_sort; simpl; lia|].
    eapply VDF_forallEDF; [apply VHasType_sort; exact I|].
    eapply VDF_forallEDF; [apply VDF_bvar; vlk|].
    eapply VDF_forallEDF; [apply VDF_bvar; vlk|].
    apply VDF_bvar; vlk. }
  eapply VDF_defeqDF; [|exact tp].
  apply VDF_sortDF; [simpl; repeat split; lia|exact I|intro; reflexivity].
Qed.

Lemma choose_typed E i :
  i = 0 \/ i = 1 -> VHasType E 1 [] (choose_proof i) choose_type.
Proof.
  intro h. unfold choose_proof, choose_type.
  eapply VDF_lamDF with (u := VLSucc (VLParam 0)); [apply VHasType_sort; simpl; lia|].
  eapply VDF_lamDF with (u := VLSucc VLZero); [apply VHasType_sort; exact I|].
  eapply VDF_lamDF with (u := VLZero); [apply VDF_bvar; vlk|].
  eapply VDF_lamDF with (u := VLZero); [apply VDF_bvar; vlk|].
  destruct h as [-> | ->]; apply VDF_bvar; vlk.
Qed.

Lemma choose_wf E : VDefEqWF E choose_equation.
Proof.
  split; [apply choose_typed; auto|]. split; [apply choose_typed; auto|].
  unfold choose_equation, choose_proof, choose_type, vclosed.
  simpl. repeat split; lia.
Qed.

Lemma pure_rule_head E df :
  VEnvPureWF E -> venv_defeqs E df ->
  exists n ls, vdf_lhs df = VConst n ls.
Proof.
  intros p. induction p as [|E n ci M _ ih _ a |E dv M _ ih _ a]; intro rule.
  - contradiction.
  - apply ih. unfold venv_add_const in a.
    destruct (venv_constants E n); [discriminate|]. inversion a; subst. exact rule.
  - destruct rule as [-> | old].
    + eexists _, _. reflexivity.
    + apply ih. unfold venv_add_const in a.
      destruct (venv_constants E (vdv_name dv)); [discriminate|].
      inversion a; subst. exact old.
Qed.

Definition choice_induct := with_equation eqInductDecl choose_equation.

Theorem strict_trace :
  exists E,
    VEnvDeclsWF [VDInduct choice_induct] E /\
    ScheduledTrace [VDInduct choice_induct] E /\
    venv_constants E q_eq_name = Some eqConst /\
    venv_defeqs E choose_equation /\
    vdf_lhs choose_equation <> vdf_rhs choose_equation /\
    ~ VEnvPureWF E /\ DefEqInjectivity E.
Proof.
  pose proof (with_equation_wf _ _ _ eqInductDecl_WF_empty (choose_wf _)) as good.
  destruct (exists_addInduct good) as [E add].
  pose proof (@VDeclWF_induct _ _ choice_induct good add) as step.
  assert (props : ProofEquations venv_empty (VDInduct choice_induct)).
  { intros M N P a b c df [<- | []]. apply choose_prop. }
  pose proof (staged_proof_step staged_empty step eq_refl props) as stage.
  assert (has : venv_defeqs E choose_equation).
  { exact (addInduct_iotas add (or_introl eq_refl)). }
  exists E. split; [exact (staged_original stage)|]. split; [exact stage|].
  split.
  - exact (@addInduct_consts _ _ _
       {| vcv_name:=q_eq_name; vcv_const:=eqConst |} add (or_introl eq_refl)).
  - split; [exact has|]. split; [discriminate|]. split.
    + intro p. destruct (pure_rule_head p has) as [n [ls impossible]]. discriminate.
    + exact (staged_injectivity stage).
Qed.

(** Certified traces extend again, with no purity side condition on the
    extended environment. Every finite number of proof equations works. *)
Definition proof_blocks (dfs : list VDefEq) :=
  map (fun d => VDInduct (equation_block d)) dfs.

Theorem proof_blocks_extend ds E dfs :
  ScheduledTrace ds E ->
  (forall d, In d dfs -> VDefEqWF E d /\ ProofRule E d) ->
  exists F,
    ScheduledTrace (proof_blocks dfs ++ ds) F /\
    SameTheory E F /\
    (forall d, In d dfs -> venv_defeqs F d) /\
    DefEqInjectivity F.
Proof.
  intros stage. induction dfs as [|d dfs ih]; intro good.
  - exists E. split; [exact stage|]. split.
    + split; intros U G a b T h; exact h.
    + split; [intros j none; contradiction|exact (staged_injectivity stage)].
  - destruct (ih (fun j h => good j (or_intror h))) as (M & early & same & all & inj).
    pose proof (VEnvDeclsWF_to_VEnvWF (staged_original early)) as wm.
    destruct (good d (or_introl eq_refl)) as [typed prop].
    pose proof (proj1 same _ _ _ _ _ (proof_rule_known typed prop)) as known.
    pose proof (arbitrary_equation_step M d (derivable_wf wm known)) as step.
    assert (ok : EquationsOK M (VDInduct (equation_block d))).
    { intros M1 M2 M3 a b c j [<- | []].
      simpl in a, b, c. inversion a; subst. inversion b; subst. inversion c; subst.
      exact known. }
    pose proof (staged_step early step (derivable_schedule step eq_refl ok)) as late.
    exists (venv_add_defeq M d). split; [exact late|]. split.
    + split; intros U G a b T h.
      * exact (VEnvOrdered_preserve_VIsDefEq (venv_add_defeq_ordered M d)
          (proj1 same _ _ _ _ _ h)).
      * exact (proj2 same _ _ _ _ _ (erase_derivable wm known h)).
    + split; [|exact (staged_injectivity late)].
      intros j [<-|hj]; [left; reflexivity|right; exact (all j hj)].
Qed.

Print Assumptions choose_prop.
Print Assumptions choose_typed.
Print Assumptions choose_wf.
Print Assumptions pure_rule_head.
Print Assumptions strict_trace.
Print Assumptions proof_blocks_extend.
