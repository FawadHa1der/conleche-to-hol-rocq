(** Rebuild a LeanPort environment from newest-first declarative history.
    These equations describe the effects of a declaration. Replay itself
    does no type checking. The reconstruction and uniqueness theorems
    apply to all seven VDecl cases, independently of the concrete reader. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel Quotient EnvDeclTheory.
From Joint Require Import PureMoreTransport.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition constants d :=
  match d with
  | VDAxiom c => [c]
  | VDDef v | VDOpaque v => [vdv_const v]
  | VDExample _ => []
  | VDMutualDef vs => map vdv_const vs
  | VDQuot => [Build_VConstVal quotConst q_name;
               Build_VConstVal quotMkConst q_mk_name;
               Build_VConstVal quotLiftConst q_lift_name;
               Build_VConstVal quotIndConst q_ind_name]
  | VDInduct i => ind_all_consts i
  end.

Definition equations d :=
  match d with
  | VDDef v => [vdef_to_defeq v]
  | VDMutualDef vs => map vdef_to_defeq vs
  | VDQuot => [quotDefEq]
  | VDInduct i => vid_iotas i
  | _ => []
  end.

Definition install A d :=
  option_map (fun B => venv_add_raw_defeqs B (equations d))
    (venv_add_const_vals A (constants d)).

Fixpoint replay ds :=
  match ds with
  | [] => Some venv_empty
  | d::rest =>
    match replay rest with
    | Some A => install A d
    | None => None
    end
  end.

Lemma batch A cs ts :
  venv_add_const_vals A (cs ++ ts) =
  match venv_add_const_vals A cs with
  | Some E => venv_add_const_vals E ts
  | None => None
  end.
Proof.
  revert A. induction cs as [|c cs ih]; intro A; [reflexivity|].
  cbn [app venv_add_const_vals].
  destruct (venv_add_const A (vcv_name c) (vcv_const c)); [apply ih|reflexivity].
Qed.

Lemma induct_step A d : install A (VDInduct d) = venv_add_induct A d.
Proof.
  unfold install, venv_add_induct. cbn [constants equations]. unfold ind_all_consts.
  rewrite batch. destruct (venv_add_const_vals A (ind_type_consts d)) as [B|]; [|reflexivity].
  rewrite batch. destruct (venv_add_const_vals B (ind_ctor_consts d)) as [C|]; [|reflexivity].
  now destruct (venv_add_const_vals C (vid_recs d)).
Qed.

Lemma quotient_step A : install A VDQuot = venv_add_quot A.
Proof.
  unfold install, venv_add_quot. cbn [constants equations venv_add_const_vals vcv_name vcv_const].
  destruct (venv_add_const A q_name quotConst) as [B|]; [|reflexivity].
  destruct (venv_add_const B q_mk_name quotMkConst) as [C|]; [|reflexivity].
  destruct (venv_add_const C q_lift_name quotLiftConst) as [D|]; [|reflexivity].
  now destruct (venv_add_const D q_ind_name quotIndConst).
Qed.

Theorem step A d E : VDeclWF A d E -> install A d = Some E.
Proof.
  destruct 1 as [A E c _ a|A E c _ a|A E cs _ a _|A E c _ a|A c _|A E _ a|A E d _ a].
  - unfold install. cbn [constants venv_add_const_vals]. now rewrite a.
  - unfold install. cbn [constants venv_add_const_vals]. unfold vdv_name,vdv_to_constant in a.
    now rewrite a.
  - unfold install. unfold venv_add_consts in a. cbn [constants]. now rewrite a.
  - unfold install. cbn [constants venv_add_const_vals]. unfold vdv_name,vdv_to_constant in a.
    now rewrite a.
  - reflexivity.
  - now rewrite quotient_step.
  - now rewrite induct_step.
Qed.

Theorem reconstruct ds E : VEnvDeclsWF ds E -> replay ds = Some E.
Proof.
  induction 1 as [|A E d ds h t ih]; [reflexivity|].
  cbn [replay]. rewrite ih. exact (step h).
Qed.

Corollary unique ds E F : VEnvDeclsWF ds E -> VEnvDeclsWF ds F -> E = F.
Proof. intros e f. pose proof (reconstruct e). pose proof (reconstruct f). congruence. Qed.

Lemma insert_effect A cs E : venv_add_const_vals A cs = Some E ->
  (forall cv, venv_constants E (vcv_name cv) = Some (vcv_const cv) <->
    In cv cs \/ venv_constants A (vcv_name cv) = Some (vcv_const cv)) /\
  (forall df, venv_defeqs E df <-> venv_defeqs A df).
Proof.
  revert A E. induction cs as [|[c n] cs ih]; intros A E add.
  - injection add as <-. cbn. intuition.
  - cbn [venv_add_const_vals vcv_name vcv_const] in add. unfold venv_add_const in add.
    destruct (venv_constants A n) eqn:none; [discriminate|].
    destruct (ih _ _ add) as [tips prior]. split; [|exact prior].
    intros [v m]. rewrite tips. cbn [venv_constants vcv_name vcv_const In].
    destruct (name_eqb m n) eqn:which.
    + apply name_eqb_eq in which. subst m. rewrite none. intuition congruence.
    + assert (m <> n) by (intros ->; rewrite name_eqb_refl in which; discriminate).
      intuition congruence.
Qed.

Theorem effects ds E : replay ds = Some E ->
  (forall cv, venv_constants E (vcv_name cv) = Some (vcv_const cv) <->
      In cv (flat_map constants ds)) /\
  (forall df, venv_defeqs E df <-> In df (flat_map equations ds)).
Proof.
  revert E. induction ds as [|d ds ih]; intros E h.
  - injection h as <-. cbn. intuition discriminate.
  - cbn [replay] in h. destruct (replay ds) as [A|] eqn:rec; [|discriminate].
    destruct (ih A eq_refl) as [old eqs]. unfold install in h.
    destruct (venv_add_const_vals A (constants d)) as [B|] eqn:add; [|discriminate].
    injection h as <-. destruct (insert_effect add) as [new fresh]. split.
    + intro c. rewrite raw_constants, new, old. cbn [flat_map]. now rewrite in_app_iff.
    + intro df. rewrite raw_equations_spec, fresh, eqs. cbn [flat_map]. now rewrite in_app_iff.
Qed.

Print Assumptions batch.
Print Assumptions induct_step.
Print Assumptions quotient_step.
Print Assumptions step.
Print Assumptions reconstruct.
Print Assumptions unique.
Print Assumptions insert_effect.
Print Assumptions effects.
