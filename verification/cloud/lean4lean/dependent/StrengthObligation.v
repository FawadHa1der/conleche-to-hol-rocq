(** Eliminate a pure signature from a formation problem. The query
    compares the identity function on A to itself. Every declaration
    step preserves that shape. The remaining local assumptions can
    therefore be reabstracted using ordinary products. *)
From Stdlib Require Import Bool.
From Joint Require Export StrengthSeal StratPackLower StratClosed
  StratReplay NestClassGuard.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.

Lemma pack_identity_one d U G A D p q :
  packedOne d U G (test_type A) (test_type A) = Some (query D p q) ->
  exists B, p = test_type B /\ q = test_type B.
Proof.
  destruct d; cbn [packedOne lowerOne]; unfold packedConstant, lowerDefinition;
    repeat match goal with
    | |- context [if ?t then _ else _] => destruct t
    end; try discriminate;
    intro h; injection h as <- <- <-; eexists; split; reflexivity.
Qed.

Lemma pack_identity ds U G A D p q :
  packedHistory ds U G (test_type A) (test_type A) = Some (query D p q) ->
  exists B, p = test_type B /\ q = test_type B.
Proof.
  revert G A. induction ds as [|d ds ih]; intros G A; cbn [packedHistory].
  - intro h. injection h as <- <- <-. now exists A.
  - destruct (packedOne d U G (test_type A) (test_type A))
      as [[F f g]|] eqn:h; [|discriminate].
    destruct (pack_identity_one h) as [B [-> ->]]. exact (ih F B).
Qed.

Lemma abstract_formation U G A :
  Form U (strat_abstract G A) <-> VCtxWF E U G /\ VIsType E U G A.
Proof.
  revert A. induction G as [|B G ih]; intro A.
  - cbn [strat_abstract VCtxWF]. unfold Form. tauto.
  - cbn [strat_abstract]. rewrite ih. split.
    + intros [wg [u h]].
      destruct (VHasType_forallE_inv VEnvWF_empty h) as [hb ha].
      exact (conj (conj wg hb) ha).
    + intros [[wg [u hb]] [v ha]]. split; [exact wg|].
      exists (VLIMax u v). exact (VHasType_forallE hb ha).
Qed.

Definition lowerForm ds U A :=
  match packedHistory ds U [] (test_type A) (test_type A) with
  | Some (query D (VLam B _) _) => strat_abstract D B
  | _ => clash
  end.

Theorem lowerForm_exact {F ds} U A :
  PureHistory F ds -> (Form U (lowerForm ds U A) <-> VIsType F U [] A).
Proof.
  intro hist.
  rewrite <- (@annotation_type F U [] (VEnvPureWF_wf (history_pure hist)) I A).
  pose proof (@packedHistory_correct F ds U [] (test_type A) (test_type A) hist) as h.
  unfold lowerForm.
  destruct (packedHistory ds U [] (test_type A) (test_type A))
    as [[D p q]|] eqn:run.
  - destruct (pack_identity run) as [B [-> ->]].
    cbn [test_type]. rewrite abstract_formation.
    cbn [validQuery] in h. split.
    + intros [wg hb].
      exact (proj2 (proj1 h (conj wg (proj2 (annotation_type VEnvWF_empty wg) hb)))).
    + intro eq. destruct (proj2 h (conj I eq)) as [wg same].
      exact (conj wg (proj1 (annotation_type VEnvWF_empty wg) same)).
  - split; [intro bad; contradiction (clash_invalid bad)|].
    intro eq. contradiction (proj2 h (conj I eq)).
Qed.

Definition declarationBound d :=
  match d with
  | VDAxiom cv => vcv_uvars cv
  | VDDef dv | VDOpaque dv | VDExample dv => vdv_uvars dv
  | _ => 0
  end.

Definition bodyForm ds dv :=
  lowerForm ds (vdv_uvars dv)
    (NestClassGuard.test [] (vdv_type dv) (vdv_value dv) (vdv_value dv)).

Lemma bodyForm_exact {F ds} dv :
  PureHistory F ds -> (Form (vdv_uvars dv) (bodyForm ds dv) <-> VDefValWF F dv).
Proof.
  intro hist. unfold bodyForm. rewrite (lowerForm_exact _ _ hist),
    (@test_isType F (history_pure hist)).
  cbn [VCtxWF]. unfold VDefValWF, VHasType. tauto.
Qed.

Definition declarationForm ds d :=
  match d with
  | VDAxiom cv => lowerForm ds (vcv_uvars cv) (vcv_type cv)
  | VDDef dv | VDOpaque dv | VDExample dv => bodyForm ds dv
  | _ => clash
  end.

Theorem declarationForm_exact {F ds} d :
  PureHistory F ds ->
  (Form (declarationBound d) (declarationForm ds d) <-> preDecl F d).
Proof.
  intro hist. destruct d as [cv|dv|dv|dv| | |];
    cbn [declarationBound declarationForm preDecl];
    try exact (bodyForm_exact _ hist);
    try solve [split; [apply clash_invalid|contradiction]].
  rewrite (lowerForm_exact _ _ hist).
  split; [|apply proj1]. intro ta. split; [exact ta|].
  destruct ta as [u h]. exact (proj1 (VIsDefEq_closedN
    (VEnvWF_closed (VEnvPureWF_wf (history_pure hist))) h (I : VCtxClosed []))).
Qed.

Print Assumptions pack_identity.
Print Assumptions abstract_formation.
Print Assumptions lowerForm_exact.
Print Assumptions bodyForm_exact.
Print Assumptions declarationForm_exact.
