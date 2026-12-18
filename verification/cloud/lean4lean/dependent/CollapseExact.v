(** A precise converse to universal retyping. In the presence of
    flatten_rule the judgments check only scope, levels and constant
    arity. This makes the fourth field *true*, despite the failures of
    the three inversion fields in the very same environment. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import Syntax Universes SemanticModel DeclarativeTyping
  TypingLemmas SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StrengthReduction TraceBoundary TraceCollapse DepthForcesSorts.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint Legal (E : VEnv) (U d : nat) (e : VExpr) : Prop :=
  match e with
  | VBVar i => i < d
  | VSort u => vlevel_wf U u
  | VConst n ls => exists c, venv_constants E n = Some c /\
                     Forall (vlevel_wf U) ls /\ length ls = vc_uvars c
  | VApp f x => Legal E U d f /\ Legal E U d x
  | VLam A b | VForallE A b => Legal E U d A /\ Legal E U (S d) b
  end.

Lemma legal_strong E U G e T b :
  VHasTypeStrong E U G e T b -> Legal E U (length G) e.
Proof.
  induction 1; cbn in *.
  - now apply VLookup_length_lt in H.
  - assumption.
  - exists ci; auto.
  - auto.
  - auto.
  - auto.
  - assumption.
  - assumption.
Qed.

Theorem expression_legal E U G e :
  VEnvWF E -> VCtxWF E U G -> VExprWF E U G e -> Legal E U (length G) e.
Proof.
  intros wf wg [T h]. exact (legal_strong (proj1 (VIsDefEqStrong_hasType'
      (VIsDefEq_strong wf wg h)))).
Qed.

Lemma legal_lookup G i : i < length G -> exists T, VLookup G i T.
Proof.
  revert i. induction G as [|A G ih]; intros [|i] h; cbn in h; try lia.
  - eexists. constructor.
  - destruct (ih i ltac:(lia)) as [T a]. exists (vlift T). now constructor.
Qed.

Lemma legal_lift E U n k d e :
  k <= d -> (Legal E U (n + d) (vliftN n k e) <-> Legal E U d e).
Proof.
  revert d k.
  induction e as [i|u|c ls|f ih a ka|A ih b kb|A ih b kb]; cbn; intros d k h.
  - unfold vliftVar. destruct (i <? k) eqn:t; [apply Nat.ltb_lt in t|]; lia.
  - reflexivity.
  - reflexivity.
  - now rewrite (ih _ _ h), (ka _ _ h).
  - rewrite (ih _ _ h), <- Nat.add_succ_r. now rewrite kb by lia.
  - rewrite (ih _ _ h), <- Nat.add_succ_r. now rewrite kb by lia.
Qed.

Section Exact.
Context {E : VEnv} (wf : VEnvWF E) (extra : venv_defeqs E flatten_rule).
Context {U : nat}.

Lemma legal_expr e G :
  VCtxWF E U G -> Legal E U (length G) e -> VExprWF E U G e.
Proof.
  revert G. induction e as [i|u|c ls|f ih a ka|A ih b kb|A ih b kb]; cbn; intros G wg h.
  - destruct (legal_lookup h) as [T ht]. exists T. exact (VDF_bvar ht).
  - eexists. now apply VHasType_sort.
  - destruct h as [ci [hc [hs hl]]]. eexists. eapply VHasType_const; eassumption.
  - destruct h as [hf ha]. destruct (ih _ wg hf) as [B tf].
    destruct (ka _ wg ha) as [A ta].
    destruct (VIsDefEq_isType wf wg ta) as [u ha'].
    assert (ty : VIsType E U G (VForallE A (VSort VLZero))).
    { eexists. apply VHasType_forallE; [exact ha'|apply VHasType_sort; exact I]. }
    eexists. exact (VHasType_app (flatten_retype wf extra wg tf ty) ta).
  - destruct h as [ha hb].
    destruct (flatten_any_type wf extra wg (ih _ wg ha)) as [u ta].
    destruct (kb (A :: G) (conj wg (ex_intro (fun w => VHasType E U G A (VSort w)) _ ta)) hb) as [B tb].
    eexists. exact (VHasType_lam ta tb).
  - destruct h as [ha hb].
    pose proof (flatten_any_type wf extra wg (ih _ wg ha)) as Aty.
    assert (wa : VCtxWF E U (A :: G)) by (now split).
    destruct (flatten_any_type wf extra wa (kb _ wa hb)) as [v tb].
    destruct Aty as [u ta]. eexists. exact (VHasType_forallE ta tb).
Qed.

Theorem collapse_exact G e f T :
  VCtxWF E U G ->
  (VIsDefEq E U G e f T <->
    Legal E U (length G) e /\ Legal E U (length G) f /\ Legal E U (length G) T).
Proof.
  intro wg. split.
  - intro h. destruct (VIsDefEq_isType wf wg h) as [u ht].
    split; [exact (expression_legal wf wg (ex_intro _ _ (VIsDefEq_refl_l h)))|].
    split; [exact (expression_legal wf wg (ex_intro _ _ (VIsDefEq_refl_r h)))|].
    exact (expression_legal wf wg (ex_intro _ _ ht)).
  - intros [a [b c]].
    exact (flatten_all wf extra wg (legal_expr wg a) (legal_expr wg b) (legal_expr wg c)).
Qed.

Lemma collapse_exact_U G e f :
  VCtxWF E U G ->
  (VIsDefEqU E U G e f <-> Legal E U (length G) e /\ Legal E U (length G) f).
Proof.
  intro wg. split.
  - intros [T h]. apply (@collapse_exact G _ _ _ wg) in h. tauto.
  - intros [a b]. exists (VSort VLZero). apply (@collapse_exact G _ _ _ wg). now cbn.
Qed.

Lemma collapse_ctx_drop n k G H :
  VCtxLiftN n k G H -> VCtxWF E U H -> VCtxWF E U G.
Proof.
  induction 1 as [Ds G size | k G H A l ih]; intro wh.
  - clear size. induction Ds; [exact wh|exact (IHDs (proj1 wh))].
  - destruct wh as [wh [u ta]]. pose proof (ih wh) as wg.
    pose proof (expression_legal wf wh (ex_intro _ _ ta)) as ok.
    destruct (lift_shape _ _ _ _ l) as [bound size].
    rewrite size, (legal_lift E U n A bound) in ok.
    split; [exact wg|]. exact (flatten_any_type wf extra wg (legal_expr wg ok)).
Qed.

Theorem collapse_weakN n k G H x y :
  VCtxWF E U H -> VCtxLiftN n k G H ->
  (VIsDefEqU E U H (vliftN n k x) (vliftN n k y) <-> VIsDefEqU E U G x y).
Proof.
  intros wh l. pose proof (collapse_ctx_drop l wh) as wg.
  destruct (lift_shape _ _ _ _ l) as [bound size].
  rewrite (collapse_exact_U _ _ wh), (collapse_exact_U _ _ wg), size.
  now rewrite !legal_lift by lia.
Qed.
End Exact.

Theorem weakening_without_inversions :
  exists E, VEnvDeclsWF [VDInduct (with_equation eqInductDecl flatten_rule)] E /\
    inverse_weakening E /\ ~ DepthPiField E /\
    VIsDefEqU E 0 [] (VSort VLZero) (VSort (VLSucc VLZero)) /\
    VIsDefEqU E 0 [] (VSort VLZero) (flatten VLZero VLZero).
Proof.
  destruct flatten_trace as [E [tr extra]].
  pose proof (VEnvDeclsWF_to_VEnvWF tr) as wf.
  assert (all : forall x y, Legal E 0 0 x -> Legal E 0 0 y -> VIsDefEqU E 0 [] x y).
  { intros x y a b. apply (@collapse_exact_U E wf extra 0 [] x y I). auto. }
  pose proof (all (VSort VLZero) (VSort (VLSucc VLZero)) I I) as bad.
  exists E. split; [exact tr|]. split; [exact (@collapse_weakN E wf extra)|].
  split.
  - intro pi. pose proof (@depth_pi_forces_sorts E wf pi 0 [] _ _ I bad []) as clash. discriminate.
  - split; [exact bad|]. apply all; [exact I|]. split; exact I.
Qed.

Print Assumptions expression_legal.
Print Assumptions legal_lift.
Print Assumptions collapse_exact.
Print Assumptions collapse_exact_U.
Print Assumptions collapse_ctx_drop.
Print Assumptions collapse_weakN.
Print Assumptions weakening_without_inversions.
