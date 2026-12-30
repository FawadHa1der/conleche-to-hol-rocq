(** A closed proposition cannot admit a sort as one of its proofs.
    This uses the injectivity of the original, unmodified history. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import LimitDecl LimitHistory SelectorTheory StratNeutral
  PrefixMatchBridge PrefixMatchRead PrefixMatchAlias.
From FibreCheck Require Import Exposure.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition P0 := lTy VLZero.
Definition L0 := L VLZero.
Definition S0 := VSort VLZero.
Definition app0 := VApp (VLam P0 (VBVar 0)) S0.

Lemma forms : VHasType model 0 [] P0 S0.
Proof.
  pose proof (@family_type model eq_refl 0 VLZero I []) as b.
  destruct (@selector_at_wf model 0 VLZero I) as [p _].
  exact (VHasType_app b p).
Qed.

Lemma inhabits : VHasType model 0 [] L0 P0.
Proof.
  exact (@VHasType_const model 0 [] nameL (vcv_const lVal) [VLZero]
    eq_refl (Forall_cons VLZero I (Forall_nil _)) eq_refl).
Qed.

Lemma distinct t u : VHasType model 0 [] t (VSort u) ->
  ~ VHasType model 0 [] t P0.
Proof.
  intros ht hp. exact (@strat_types_not_proofs model 0 [] t u P0
    (VEnvDeclsWF_to_VEnvWF (history original)) (safe original) I ht hp forms).
Qed.

Theorem no_header : ~ VIsType model 0 [] L0.
Proof. intros [u ht]. exact (distinct ht inhabits). Qed.

Theorem no_body : ~ VHasType model 0 [] S0 P0.
Proof. exact (distinct (VHasType_sort model 0 [] VLZero I)). Qed.

Theorem no_application : ~ VExprWF model 0 [] app0.
Proof.
  intros [T h].
  pose proof (VEnvDeclsWF_to_VEnvWF (history original)) as wf.
  pose proof (safe original) as inj.
  pose proof (I : VCtxWF model 0 []) as wg.
  destruct (VHasType_app_inv wf wg h) as (A&B&hf&hx).
  pose proof (VHasType_lam forms (VDF_bvar (VLookupZero P0 []))) as id.
  destruct (VIsDefEqU_forallE_inv wf inj wg (VIsDefEq_uniqU wf inj wg hf id))
    as [[u dom] _]. exact (no_body (VDF_defeqDF dom hx)).
Qed.

Print Assumptions forms.
Print Assumptions inhabits.
Print Assumptions distinct.
Print Assumptions no_header.
Print Assumptions no_body.
Print Assumptions no_application.
