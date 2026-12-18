(** The definition-extension step for conversion decision. Typable
    endpoints are equal exactly when their simultaneous unfoldings are.
    No computation inspects the derivations of endpoint typability. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem delta_convert {E F dv U G x y} :
  VEnvWF E -> DefEqInjectivity E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  let M := venv_add_defeq F (vdef_to_defeq dv) in
  let f := vunfold_const (vdv_name dv) (vdv_value dv) in
  VCtxWF M U G -> VExprWF M U G x -> VExprWF M U G y ->
  VCtxWF E U (map f G) /\ VExprWF E U (map f G) (f x) /\
  VExprWF E U (map f G) (f y) /\
  (VIsDefEqU E U (map f G) (f x) (f y) <-> VIsDefEqU M U G x y).
Proof.
  intros wf inj valid add M f wg [A tx] [B ty].
  split; [exact (ad_forward_ctx wf valid add wg)|].
  split; [exists (f A); exact (ad_forward wf valid add tx)|].
  split; [exists (f B); exact (ad_forward wf valid add ty)|].
  split.
  - intros [T eq].
    pose proof (@ad_wf2 E dv F wf valid add) as wm.
    pose proof (@DefEqInjectivity_add_def E dv F wf inj valid add) as im.
    pose proof (ad_hasType_unf wf valid add wg tx) as ux.
    pose proof (ad_hasType_unf wf valid add wg ty) as uy.
    pose proof (ad_lift_back wf valid add wg eq) as mid.
    exists A.
    exact (VIsDefEq_trans_l wm im wg ux
      (VIsDefEq_trans_l wm im wg mid (VDF_symm uy))).
  - intros [T eq]. exists (f T). exact (ad_forward wf valid add eq).
Qed.

Print Assumptions delta_convert.
