(** What the pullback sees at the disputed admission. In the empty
    theory the recursor projects its minor, so the observed result
    reduces even at an open variable. This does not use proof
    irrelevance or an extra equation. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory.
From Joint Require Import Interpret.
From Reach Require Import Positive Pull Read.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition m := interpret images motive0.
Definition minor_type := VForallE prop (VApp m (VApp ctor (VBVar 0))).

Lemma beta_motive G : VIsDefEq venv_empty 0 (prop::G)
  (VApp m (VApp ctor (VBVar 0))) (VSort u3) (VSort u4).
Proof.
  exact (VDF_beta (VHasType_sort venv_empty 0 (prop::prop::G) u3 I)
    (VHasType_app (ctor_type 0 (prop::G)) (VDF_bvar (VLookupZero prop G)))).
Qed.

Lemma minor_conversion G : VIsDefEq venv_empty 0 G minor_type
  (VForallE prop (VSort u3)) (VSort (VLIMax u1 u4)).
Proof. exact (VDF_forallEDF (sort_prop 0 G) (beta_motive G)). Qed.

Lemma projection : VIsDefEq venv_empty 0 [prop]
  (VApp (VApp (interpret images (VConst F [u4])) m) minor0)
  minor0 (VForallE prop (VSort u3)).
Proof.
  assert (wm : VHasType venv_empty 0 [prop] m (VForallE prop (VSort u4))).
  { exact (VHasType_lam (sort_prop 0 [prop]) (VHasType_sort _ _ _ u3 I)). }
  assert (wf : VHasType venv_empty 0 [prop] minor0 minor_type).
  { exact (VDF_defeqDF (VDF_symm (minor_conversion [prop]))
      (VHasType_lam (sort_prop 0 [prop]) (VHasType_sort _ _ _ u2 I))). }
  assert (wt : VHasType venv_empty 0 (VForallE prop (VSort u4)::[prop]) (pre 1)
    (VSort (VLIMax u1 u4))).
  { assert (lv : Forall (vlevel_wf 0) [u4]) by (constructor; [exact I|constructor]).
    exact (VIsDefEq_instL lv (pre_type [prop])). }
  assert (first : VIsDefEq venv_empty 0 [prop]
    (VApp (interpret images (VConst F [u4])) m)
    (VLam minor_type (VBVar 0)) (VForallE minor_type minor_type)).
  { exact (VDF_beta (VHasType_lam wt
      (VDF_bvar (VLookupZero (pre 1) [VForallE prop (VSort u4);prop]))) wm). }
  exact (VDF_defeqDF (minor_conversion [prop])
    (VDF_trans (VDF_appDF first wf)
      (VDF_beta (VDF_bvar (VLookupZero minor_type [prop])) wf))).
Qed.

Theorem observed : VIsDefEq venv_empty 0 (map (interpret images) [B])
  (interpret images (observe (VBVar 0))) (VSort u2) (VSort u3).
Proof.
  assert (p : VHasType venv_empty 0 [prop] (VBVar 0) prop)
    by exact (VDF_bvar (VLookupZero prop [])).
  exact (VDF_trans (VDF_appDF projection p)
    (VDF_beta (VHasType_sort venv_empty 0 [prop;prop] u2 I) p)).
Qed.

Theorem products : VIsDefEq venv_empty 0 []
  (interpret images target) (interpret images (VForallE B (VSort u2)))
  (VSort (VLIMax u1 u3)).
Proof. exact (VDF_forallEDF (sort_prop 0 []) observed). Qed.

Theorem admission : VHasType venv_empty 0 [] (interpret images value) (interpret images target).
Proof.
  exact (VDF_defeqDF (VDF_symm products)
    (VHasType_lam (sort_prop 0 []) (VHasType_sort _ _ _ u1 I))).
Qed.

Print Assumptions beta_motive.
Print Assumptions minor_conversion.
Print Assumptions projection.
Print Assumptions observed.
Print Assumptions products.
Print Assumptions admission.
