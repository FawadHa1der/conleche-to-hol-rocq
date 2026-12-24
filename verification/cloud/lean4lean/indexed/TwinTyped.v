(** A typed call to the dual eliminator determines its branch fibre.
    The motive is arbitrary, including motives depending on both
    the selector and its proof. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import TypedIotaExact FamilyHead LimitDecl LimitHistory
  LimitTelescope LimitDependent.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition spine v M l r i t :=
  VApp (VApp (VApp (VApp (VApp (F v) M) l) r) i) t.
Definition tag (b:bool) v := if b then P v else Q v.
Definition leaf (b:bool) v := if b then L v else R v.
Definition side {A:Type} (b:bool) (l r:A) := if b then l else r.

Section Typed.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E)
  (base:Base E) (installed:venv_constants E nameF = Some (vcv_const (recVal VLZero)))
  {U:nat} {G:list VExpr} (valid:VCtxWF E U G).

Lemma telescope v M l r i t A : VHasType E U G (spine v M l r i t) A ->
  vlevel_wf U v /\
  VHasType E U G M (VForallE (T v) (VForallE (VApp (B v) (VBVar 0)) (VSort VLZero))) /\
  VHasType E U G l (VApp (VApp M (P v)) (L v)) /\
  VHasType E U G r (VApp (VApp M (Q v)) (R v)) /\
  VHasType E U G i (T v) /\ VHasType E U G t (VApp (B v) i) /\
  VHasType E U G (spine v M l r i t) (VApp (VApp M i) t).
Proof.
  intro src.
  destruct (VHasType_app_inv wf valid src) as (? & ? & e4 & _).
  destruct (VHasType_app_inv wf valid e4) as (? & ? & e3 & _).
  destruct (VHasType_app_inv wf valid e3) as (? & ? & e2 & _).
  destruct (VHasType_app_inv wf valid e2) as (? & ? & e1 & _).
  destruct (VHasType_app_inv wf valid e1) as (? & ? & f & _).
  destruct (VHasType_const_inv wf valid f) as (ci & _ & levels & _).
  pose proof (@VHasType_const E U G nameF _ [v] installed levels eq_refl) as ft.
  destruct (argument wf inj valid ft e1) as [m h1].
  destruct (argument wf inj valid h1 e2) as [a h2].
  destruct (argument wf inj valid h2 e3) as [b h3].
  destruct (argument wf inj valid h3 e4) as [c h4].
  destruct (argument wf inj valid h4 src) as [d full].
  inversion levels;subst. cbn in a,b,d,full.
  rewrite !vliftN_zero in a. rewrite vinst_vliftN,vliftN_zero in b.
  rewrite vliftN_zero in d. repeat rewrite vinst_vliftN_gen in full by lia.
  rewrite !vliftN_zero in full. repeat split;assumption.
Qed.

Lemma constructor_type b w : vlevel_wf U w ->
  VHasType E U G (leaf b w) (VApp (B w) (tag b w)).
Proof.
  intro ok. destruct b.
  - exact (@VHasType_const E U G _ _ [w] (knowsL base) (Forall_cons w ok (Forall_nil _)) eq_refl).
  - exact (@VHasType_const E U G _ _ [w] (knowsR base) (Forall_cons w ok (Forall_nil _)) eq_refl).
Qed.

Lemma selected v M l r i b A :
  rigid E (B v) -> VHasType E U G (spine v M l r i (leaf b v)) A ->
  VIsDefEqU E U G i (tag b v) /\
  VIsDefEq E U G (spine v M l r i (leaf b v)) (side b l r) A.
Proof.
  intros cancel src.
  destruct (telescope src) as (ok & m & a & c & hi & ht & full).
  pose proof (VHasType_app (family_type (knowsB base) ok G) hi) as form.
  pose proof (VIsDefEq_uniqU wf inj valid ht (constructor_type b ok)) as same.
  pose proof (cancel _ _ _ _ _ valid (VIsDefEqU_of_l wf inj valid same form)) as arg.
  split;[exact arg|].
  pose proof (VIsDefEqU_of_l wf inj valid arg hi) as eq.
  pose proof (VDF_appDF m eq) as head. cbn in head. rewrite vliftN_zero in head.
  pose proof (VDF_appDF head ht) as fibre.
  assert (minor : VHasType E U G (side b l r) (VApp (VApp M (tag b v)) (leaf b v)))
    by (destruct b;assumption).
  exact (VIsDefEq_trans_l wf inj valid src (VDF_proofIrrel (VIsDefEq_refl_l fibre)
    full (VDF_defeqDF (VDF_symm fibre) minor))).
Qed.

Lemma change_level b w v : vlevel_wf U w -> vlevel_wf U v -> vlevel_equiv w v ->
  VIsDefEq E U G (leaf b w) (leaf b v) (VApp (B w) (tag b w)).
Proof.
  intros hw hv eq.
  assert (both : Forall2 vlevel_equiv [w] [v]) by (constructor;[exact eq|constructor]).
  destruct b.
  - exact (@VDF_constDF E U G _ _ _ _ (knowsL base)
      (Forall_cons w hw (Forall_nil _)) (Forall_cons v hv (Forall_nil _)) eq_refl both).
  - exact (@VDF_constDF E U G _ _ _ _ (knowsR base)
      (Forall_cons w hw (Forall_nil _)) (Forall_cons v hv (Forall_nil _)) eq_refl both).
Qed.

(** Recover universe equality from typing before changing the major. *)
Theorem dispatch v M l r i b w A :
  rigid E (B v) ->
  (forall x y, VIsDefEq E U G (VApp (B v) x) (VApp (B w) y) (VSort VLZero) ->
    vlevel_equiv v w) ->
  VHasType E U G (spine v M l r i (leaf b w)) A ->
  vlevel_equiv v w /\ VIsDefEqU E U G i (tag b v) /\
  VIsDefEq E U G (spine v M l r i (leaf b w)) (side b l r) A.
Proof.
  intros cancel levels src.
  destruct (telescope src) as (ok & _ & _ & _ & hi & ht & _).
  assert (hw : vlevel_wf U w).
  { destruct b;destruct (VHasType_const_inv wf valid ht) as (? & _ & a & _);
      inversion a;assumption. }
  pose proof (VHasType_app (family_type (knowsB base) ok G) hi) as form.
  pose proof (VIsDefEq_uniqU wf inj valid ht (constructor_type b hw)) as same.
  pose proof (levels _ _ (VIsDefEqU_of_l wf inj valid same form)) as eq.
  pose proof (change_level b hw ok (vlevel_equiv_symm eq)) as ctor.
  destruct (VHasType_app_inv wf valid src) as (X & Y & op & arg).
  pose proof (VIsDefEq_trans_l wf inj valid src
    (VDF_appDF op (VIsDefEq_trans_l wf inj valid arg ctor))) as path.
  destruct (selected cancel (VIsDefEq_refl_r path)) as [a c].
  exact (conj eq (conj a (VDF_trans path c))).
Qed.
End Typed.

Print Assumptions telescope.
Print Assumptions constructor_type.
Print Assumptions selected.
Print Assumptions change_level.
Print Assumptions dispatch.
