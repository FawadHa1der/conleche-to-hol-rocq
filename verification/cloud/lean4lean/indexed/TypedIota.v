(** An indexed singleton computes at the supplied index, independently
    of the major proof. This statement needs no constructor shape,
    explicit motive typing or syntactic agreement between indices. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import IndexedDecl IndexedHistory IndexedDelta SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition have E :=
  Base E false /\
  venv_constants E nameF = Some (fSig false 1 (VLParam 0)) /\
  venv_defeqs E (rule false 1 (VLParam 0)).

Definition spine f M m i t := VApp (VApp (VApp (VApp f M) m) i) t.
Definition direct v := spine (VConst nameF [v]).

Section Typed.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E) (installed:have E)
  {U:nat} {G:list VExpr} (valid:VCtxWF E U G).

Lemma unfold_head v : vlevel_wf U v ->
  VIsDefEq E U G (VConst nameF [v]) (body false v) (recTy false v).
Proof.
  intro w. destruct installed as [base [f df]].
  pose proof (proj1 (@iota_iff_delta E false 1 (VLParam 0) base (le_n 1) f (VEnvWF_closed wf))
    (@VIsDefEq_extra0 E _ wf df)) as delta.
  pose proof (@VIsDefEq_instL E 1 U [v] [] _ _ _
    (Forall_cons v w (Forall_nil _)) delta) as local.
  exact (VIsDefEq_weak0 G (VEnvWF_closed wf) local).
Qed.

Lemma under_app f h a b T :
  (forall S, VHasType E U G f S -> VIsDefEq E U G f h S) ->
  (forall R, VHasType E U G a R -> VIsDefEq E U G a b R) ->
  VHasType E U G (VApp f a) T -> VIsDefEq E U G (VApp f a) (VApp h b) T.
Proof.
  intros fn arg ty. destruct (VHasType_app_inv wf valid ty) as (A & B & hf & ha).
  exact (VIsDefEq_trans_l wf inj valid ty (VDF_appDF (fn _ hf) (arg _ ha))).
Qed.

Lemma expand v M m i t T :
  VHasType E U G (direct v M m i t) T ->
  VIsDefEq E U G (direct v M m i t) (spine (body false v) M m i t) T.
Proof.
  unfold direct,spine. do 4 (apply under_app; [intro|auto]).
  intro h. destruct (VHasType_const_inv wf valid h) as (c & _ & ok & _).
  inversion ok;subst. exact (VIsDefEq_trans_l wf inj valid h (@unfold_head v ltac:(assumption))).
Qed.

Lemma spine_beta v M m i t :
  VWHRedS E U vpat_empty G (spine (body false v) M m i t) (VApp m i).
Proof.
  unfold spine,body,IndexedDecl.bind.
  refine (VRTC_head (VWHR_app t (VWHR_app i (VWHR_app m (VWHR_beta G _ _ M)))) _).
  refine (VRTC_head (VWHR_app t (VWHR_app i (VWHR_beta G _ _ m))) _).
  refine (VRTC_head (VWHR_app t (VWHR_beta G _ _ i)) _).
  refine (VRTC_head (VWHR_beta G _ _ t) _).
  cbn. rewrite vinst_vliftN_gen by lia.
  rewrite !vinst_vliftN, !vliftN_zero. exact VRTC_rfl.
Qed.

Theorem supplied v M m i t T :
  VHasType E U G (direct v M m i t) T ->
  VIsDefEq E U G (direct v M m i t) (VApp m i) T.
Proof.
  intro ty. pose proof (expand ty) as eq.
  exact (VDF_trans eq (safe_wh_star wf inj valid (spine_beta v M m i t)
    (VIsDefEq_refl_r eq))).
Qed.

Theorem field v M m i t P T :
  VHasType E U G (direct v M m i t) T -> VIsDefEqU E U G i P ->
  VIsDefEq E U G (direct v M m i t) (VApp m P) T.
Proof.
  intros ty eq. pose proof (supplied ty) as lhs.
  refine (VDF_trans lhs (under_app _ _ (VIsDefEq_refl_r lhs))); [auto|].
  intro R. exact (VIsDefEqU_of_l wf inj valid eq).
Qed.
End Typed.

Print Assumptions unfold_head.
Print Assumptions under_app.
Print Assumptions expand.
Print Assumptions spine_beta.
Print Assumptions supplied.
Print Assumptions field.
