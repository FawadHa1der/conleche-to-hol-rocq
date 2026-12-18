(** Reconstruct a type in the original environment from an inferred
    type of the lowered term. Unfolding a transparent definition needs
    no change of type. Removing a constant needs a substitution sending
    each variable in the extra telescope back to a constant instance. *)
From Joint Require Export StratTraceLower.
From Joint Require Import StrengthRawDelta Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition restoreConstant cv G x T :=
  vsubst (ac_subst (vcv_name cv) (visible (vcv_name cv) G x x) (length G)) T.

Definition restoreOne d G x T :=
  match d with
  | VDAxiom cv => restoreConstant cv G x T
  | VDOpaque dv => restoreConstant (vdv_const dv) G x T
  | _ => T
  end.

Lemma lowerConstant_restore {E F cv U G x D p q T} :
  VEnvPureWF E -> VConstantWF E (vcv_const cv) ->
  venv_add_const E (vcv_name cv) (vcv_const cv) = Some F ->
  lowerConstant cv U G x x = Some (query D p q) ->
  VCtxWF E U D -> VHasType E U D p T ->
  VCtxWF F U G /\ VHasType F U G x (restoreConstant cv G x T).
Proof.
  intros pure ct add lowered.
  set (c := vcv_name cv). set (ci := vcv_const cv).
  set (M := visible c G x x).
  unfold lowerConstant in lowered. fold c ci M in lowered.
  destruct (scopedQuery U G x x && validInstances ci U M)%bool eqn:checks; [|discriminate].
  injection lowered as <- <- <-. intros we tx.
  rewrite Bool.andb_true_iff, scopedQuery_iff, validInstances_iff in checks.
  destruct checks as [[cg [lg [cx [lx _]]]] valid].
  destruct (visible_spec c G x x) as [ig [ix _]].
  unfold erase_at_ctx, erase_at in we, tx.
  rewrite (@erase_ctx_same c (slot M) (ideq M) G (fun l h => slot_ideq (ig l h))) in we, tx.
  rewrite (@erase_same c (slot M) (ideq M) _ x (fun l h => slot_ideq (ix l h))) in tx.
  pose proof (VEnvPureWF_wf pure) as wf.
  pose proof (@erase_raw_ctx E c ci F wf ct add U G M cg lg valid ig we) as wg.
  split; [exact wg|].
  exact (@ac_lift_back E c ci F wf ct add U (repEdges M) M G x x T
    (repEdges_valid valid) valid (edge_coverage (@repEdges_incl M)) wg we ig
    cx lx ix cx lx ix tx).
Qed.

Lemma lowerDefinition_restore {E F dv U G x D p q T} :
  VEnvPureWF E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  let M := venv_add_defeq F (vdef_to_defeq dv) in
  lowerDefinition dv U G x x = Some (query D p q) ->
  VCtxWF E U D -> VHasType E U D p T ->
  VCtxWF M U G /\ VHasType M U G x T.
Proof.
  intros pure ct add M lowered.
  unfold lowerDefinition in lowered.
  destruct (validInstances (vdv_to_constant dv) U (visible (vdv_name dv) G x x))
    eqn:valid; [|discriminate].
  injection lowered as <- <- <-. intros we tx.
  apply validInstances_iff in valid.
  destruct (visible_spec (vdv_name dv) G x x) as [ig [ix _]].
  pose proof (VEnvPureWF_wf pure) as wf.
  pose proof (pure_injectivity pure) as inj.
  pose proof (@delta_restore_context E F dv wf inj ct add U G (visible_sub valid ig) we) as wg.
  split; [exact wg|].
  exact (VIsDefEq_refl_r (@delta_restore E F dv wf inj ct add U x G T
    wg (visible_sub valid ix) (ad_lift_back wf ct add wg tx))).
Qed.

Lemma lowerOne_reflexive {d U G x D p q} :
  lowerOne d U G x x = Some (query D p q) -> p = q.
Proof.
  destruct d; cbn [lowerOne]; unfold lowerConstant, lowerDefinition;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    intro h; try discriminate; injection h; congruence.
Qed.

Print Assumptions lowerConstant_restore.
Print Assumptions lowerDefinition_restore.
Print Assumptions lowerOne_reflexive.
