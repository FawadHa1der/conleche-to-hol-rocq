(** Executable witnesses for pure environments. Declarations are listed
    newest first, so reading the head performs one inverse extension.
    A history is a certificate in Prop, and its list is ordinary data. *)
From Joint Require Export StratVisible.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive PureHistory : VEnv -> list VDecl -> Prop :=
| ph_empty : PureHistory venv_empty []
| ph_axiom E ds cv F :
    PureHistory E ds -> VConstantWF E (vcv_const cv) ->
    venv_add_const E (vcv_name cv) (vcv_const cv) = Some F ->
    PureHistory F (VDAxiom cv :: ds)
| ph_def E ds dv F :
    PureHistory E ds -> VDefValWF E dv ->
    venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
    PureHistory (venv_add_defeq F (vdef_to_defeq dv)) (VDDef dv :: ds)
| ph_opaque E ds dv F :
    PureHistory E ds -> VDefValWF E dv ->
    venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
    PureHistory F (VDOpaque dv :: ds)
| ph_example E ds dv :
    PureHistory E ds -> VDefValWF E dv ->
    PureHistory E (VDExample dv :: ds).

Theorem history_pure {E ds} : PureHistory E ds -> VEnvPureWF E.
Proof.
  induction 1 as [|E ds cv F tr ih wc add|E ds dv F tr ih wd add|
    E ds dv F tr ih wd add|E ds dv tr ih wd].
  - exact VEP_empty.
  - exact (@VEP_add_const E _ _ F ih wc add).
  - exact (@VEP_add_def E dv F ih wd add).
  - exact (@VEP_add_const E _ _ F ih (VDefValWF_to_VConstantWF (VEnvPureWF_wf ih) wd) add).
  - exact ih.
Qed.

Theorem pure_history {E} : VEnvPureWF E -> exists ds, PureHistory E ds.
Proof.
  induction 1 as [|E c ci F tr [ds ih] wc add|E dv F tr [ds ih] wd add].
  - exists []. exact ph_empty.
  - exists (VDAxiom (Build_VConstVal ci c) :: ds). econstructor; eassumption.
  - exists (VDDef dv :: ds). econstructor; eassumption.
Qed.

Corollary pure_iff_history E : VEnvPureWF E <-> exists ds, PureHistory E ds.
Proof. split; [exact pure_history|intros [ds h];exact (history_pure h)]. Qed.

Theorem history_step {F d ds} :
  PureHistory F (d :: ds) -> exists E, PureHistory E ds /\ VDeclWF E d F.
Proof.
  intro h. inversion h; subst; (eexists; split; [eassumption|econstructor; eassumption]).
Qed.

Print Assumptions pure_iff_history.
Print Assumptions history_step.
