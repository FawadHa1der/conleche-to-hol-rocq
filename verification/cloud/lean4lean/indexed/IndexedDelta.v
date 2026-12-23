(** Replace the entire indexed recursor by an ordinary transparent
    definition, retaining the actual family and constructor constants.
    This works inside the source theory, even on judgments with constants. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import PullTrace StrengthClosed IndexedDecl IndexedHistory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition dom := VApp B (VBVar 0).
Definition rhs := VApp (VBVar 2) (VBVar 1).
Definition body w v := bind w v (VLam dom rhs).
Definition definition w U v := Build_VDefVal
  (Build_VConstVal (fSig w U v) nameF) (body w v).
Definition expansion w U v := vdef_to_defeq (definition w U v).

Lemma fresh_app E U G f A T : VEnvClosed E ->
  VHasType E U G f (VForallE A T) ->
  VHasType E U (A::G) (VApp (vlift f) (VBVar 0)) T.
Proof.
  intros cl h. pose proof (VHasType_app (VIsDefEq_weak A cl h)
    (@VDF_bvar E U _ _ _ (VLookupZero A G))) as a.
  unfold vinst0 in a. now rewrite vinst_vliftN_bvar0 in a.
Qed.

Lemma under_lambda E U G A T x y u :
  VEnvClosed E -> VHasType E U G A (VSort u) ->
  VHasType E U (A::G) x T -> VHasType E U (A::G) y T ->
  (VIsDefEq E U G (VLam A x) (VLam A y) (VForallE A T) <->
   VIsDefEq E U (A::G) x y T).
Proof.
  intros cl a hx hy. split.
  - intro h. exact (apply_at_fresh cl h hx hy).
  - exact (VDF_lamDF a).
Qed.

Lemma under_eta E U G A T f y u :
  VEnvClosed E -> VHasType E U G A (VSort u) ->
  VHasType E U G f (VForallE A T) -> VHasType E U (A::G) y T ->
  (VIsDefEq E U G f (VLam A y) (VForallE A T) <->
   VIsDefEq E U (A::G) (VApp (vlift f) (VBVar 0)) y T).
Proof.
  intros cl a hf hy. split.
  - intro h. exact (apply_at_fresh cl (VDF_trans (VDF_eta hf) h) (fresh_app cl hf) hy).
  - intro h. exact (VDF_trans (VDF_symm (VDF_eta hf)) (VDF_lamDF a h)).
Qed.

Definition neutral U := VApp (VApp (VApp (VConst nameF (vlevel_params U))
  (VBVar 2)) (VBVar 1)) (VBVar 0).
Definition point_type := VForallE dom (fibre 3 (VBVar 1) (VBVar 0)).

Section Derive.
Context {E:VEnv} {w:bool} {U:nat} {v:VLevel}
  (h:Base E w) (wv:vlevel_wf U v).

Lemma tdom : VHasType E U (ctx w v) dom prop.
Proof.
  exact (VHasType_app (@tb E w U h _) (@VDF_bvar E U _ _ _ (VLookupZero prop _))).
Qed.

(** t : B i is arbitrary. Change M (index i) (C i) to M i t by first
    comparing the indices, then comparing proofs at the left index. *)
Lemma at_major :
  VIsDefEq E U (dom :: ctx w v) (vlift (result w 2))
    (fibre 3 (VBVar 1) (VBVar 0)) (VSort v).
Proof.
  set (G := dom :: ctx w v).
  assert (m : VHasType E U G (VBVar 3) (motive v)) by (apply VDF_bvar; unfold G,ctx; vlk).
  assert (p : VHasType E U G (VBVar 1) prop) by (apply VDF_bvar; unfold G,ctx; vlk).
  assert (t : VHasType E U G (VBVar 0) (VApp B (VBVar 1))) by (apply VDF_bvar; unfold G; vlk).
  pose proof (index_eq w p) as eq.
  pose proof (VDF_proofIrrel (VHasType_app (tb h G) (VIsDefEq_refl_l eq))
    (tc h p) (VDF_defeqDF (VDF_symm (VDF_appDF (tb h G) eq)) t)) as irrel.
  destruct w; exact (VDF_appDF (VDF_appDF m eq) irrel).
Qed.

Lemma trhs : VHasType E U (dom :: ctx w v) rhs (fibre 3 (VBVar 1) (VBVar 0)).
Proof.
  refine (VDF_defeqDF at_major _).
  assert (a : VHasType E U (dom :: ctx w v) (VBVar 2) (VForallE prop (result w 4)))
    by (destruct w; apply VDF_bvar; unfold ctx; vlk).
  assert (p : VHasType E U (dom :: ctx w v) (VBVar 1) prop) by (apply VDF_bvar; unfold ctx; vlk).
  destruct w; exact (VHasType_app a p).
Qed.

Lemma definition_typed : VDefValWF E (definition w U v).
Proof. exact (bind_typed h wv (VHasType_lam tdom trhs)). Qed.

Context (k:venv_constants E nameF = Some (fSig w U v)) (cl:VEnvClosed E).

Lemma neutral_typed : VHasType E U (ctx w v) (neutral U) point_type.
Proof.
  exact (VHasType_app (applied h wv k) (@VDF_bvar E U _ _ _ (VLookupZero prop _))).
Qed.

Lemma expand_to_neutral :
  Derivable E (expansion w U v) <->
  VIsDefEq E U (ctx w v) (neutral U) (VLam dom rhs) point_type.
Proof.
  pose proof (f_typed h wv [] k) as f.
  pose proof (fresh_app cl f) as f1.
  pose proof (fresh_app cl f1) as f2.
  pose proof (VHasType_lam tdom trhs) as ty.
  pose proof (VHasType_sort E U [minor w;motive v] VLZero I) as p.
  pose proof (@tminor E w U v h) as a.
  exact (iff_trans (under_eta cl (tm h wv []) f (VHasType_lam a (VHasType_lam p ty)))
    (iff_trans (under_eta cl a f1 (VHasType_lam p ty)) (under_eta cl p f2 ty))).
Qed.

Lemma iota_at_field :
  Derivable E (rule w U v) <->
  VIsDefEq E U (ctx w v) (call w U) branch (result w 2).
Proof.
  pose proof (tcall h wv k) as x. pose proof (@tbranch E w U v) as y.
  pose proof (VHasType_sort E U [minor w;motive v] VLZero I) as p.
  pose proof (@tminor E w U v h) as a.
  exact (iff_trans (under_lambda cl (tm h wv [])
    (VHasType_lam a (VHasType_lam p x)) (VHasType_lam a (VHasType_lam p y)))
    (iff_trans (under_lambda cl a (VHasType_lam p x) (VHasType_lam p y))
      (under_lambda cl p x y))).
Qed.

Lemma expose_index :
  VIsDefEq E U (ctx w v) (call w U)
    (VApp (neutral U) (VApp C (VBVar 0))) (result w 2).
Proof.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [minor w;motive v])) as p.
  pose proof (VDF_appDF (applied h wv k) (index_eq w p)) as a.
  pose proof (tc h p) as c. destruct w; exact (VDF_appDF a c).
Qed.

Lemma point_to_function :
  VIsDefEq E U (ctx w v) (call w U) branch (result w 2) ->
  VIsDefEq E U (ctx w v) (neutral U) (VLam dom rhs) point_type.
Proof.
  intro point. apply (proj2 (under_eta cl tdom neutral_typed trhs)).
  pose proof (VDF_trans (VDF_symm expose_index) point) as at_c.
  pose proof (VDF_defeqDF at_major (VIsDefEq_weak dom cl at_c)) as at_t.
  refine (VDF_trans _ at_t).
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero dom (ctx w v))) as t.
  assert (c : VHasType E U (ctx w v) (VApp C (VBVar 0)) dom).
  { pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [minor w;motive v])) as p.
    exact (VDF_defeqDF (VDF_appDF (tb h _) (index_eq w p)) (tc h p)). }
  exact (VDF_appDF (VIsDefEq_weak dom cl neutral_typed)
    (VDF_proofIrrel (VIsDefEq_weak dom cl tdom) t (VIsDefEq_weak dom cl c))).
Qed.

Lemma function_to_point :
  VIsDefEq E U (ctx w v) (neutral U) (VLam dom rhs) point_type ->
  VIsDefEq E U (ctx w v) (call w U) branch (result w 2).
Proof.
  intro fn. refine (VDF_trans expose_index _).
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [minor w;motive v])) as p.
  pose proof (index_eq w p) as eq.
  pose proof (tc h p) as c.
  pose proof (VDF_defeqDF (VDF_appDF (tb h _) eq) c) as cx.
  pose proof (VDF_trans (VDF_appDF fn cx) (VDF_beta trhs cx)) as reduced.
  assert (m : VHasType E U (ctx w v) (VBVar 2) (motive v)) by (apply VDF_bvar; unfold ctx; vlk).
  destruct w; exact (VDF_defeqDF (VDF_symm (VDF_appDF (VDF_appDF m eq) c)) reduced).
Qed.

Theorem iota_iff_delta : Derivable E (rule w U v) <-> Derivable E (expansion w U v).
Proof.
  rewrite iota_at_field, expand_to_neutral. split; [exact point_to_function|exact function_to_point].
Qed.
End Derive.

Print Assumptions fresh_app.
Print Assumptions under_lambda.
Print Assumptions under_eta.
Print Assumptions tdom.
Print Assumptions at_major.
Print Assumptions trhs.
Print Assumptions definition_typed.
Print Assumptions neutral_typed.
Print Assumptions expand_to_neutral.
Print Assumptions iota_at_field.
Print Assumptions expose_index.
Print Assumptions point_to_function.
Print Assumptions function_to_point.
Print Assumptions iota_iff_delta.
