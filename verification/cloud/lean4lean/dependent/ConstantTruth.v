(** Every dependent judgment can be tested by equality of two provable
    propositions or, dually, of two refutable propositions. The copies
    of the classifier in a tautology retain their full intensional data. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain StratClosed StratGeneric EmptyKernel
  Injectivity Classifier Heterogeneous.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation wf := VEnvWF_empty.
Local Abbreviation prop := (VSort VLZero).

Definition taut (p : VExpr) := VForallE p (vlift p).
Definition taut_proof (p : VExpr) := VLam p (VBVar 0).
Definition cover (b : bool) (p : VExpr) :=
  if b then taut p else strat_probe (taut p).

Lemma taut_typed {U G P} :
  VHasType E U G P prop -> VHasType E U G (taut_proof P) (taut P).
Proof.
  intro ty. exact (VHasType_lam ty (VHasType_bvar E U (VLookupZero P G))).
Qed.

Lemma taut_map {U G P Q} :
  VIsDefEq E U G P Q prop -> VIsDefEq E U G (taut P) (taut Q) prop.
Proof.
  intro h.
  exact (VDF_defeqDF
    (@VDF_sortDF E U G (VLIMax VLZero VLZero) VLZero (conj I I) I (fun _ => eq_refl))
    (VDF_forallEDF h (VIsDefEq_weak P (VEnvWF_closed wf) h))).
Qed.

Lemma cover_map {U G P Q} b :
  VCtxWF E U G ->
  VIsDefEq E U G P Q prop -> VIsDefEq E U G (cover b P) (cover b Q) prop.
Proof.
  intros wg h. destruct b; [exact (taut_map h)|].
  exact (strat_probe_map wf wg (ex_intro _ _ (taut_map h))).
Qed.

Lemma cover_inv {U G P Q} b :
  VCtxWF E U G ->
  VIsDefEqU E U G (cover b P) (cover b Q) -> SortedEq E U G P Q.
Proof.
  intros wg eq. assert (h : VIsDefEqU E U G (taut P) (taut Q)).
  { destruct b; [exact eq|].
    destruct (VIsDefEqU_forallE_inv wf empty_injectivity wg eq) as [[s eq'] _].
    eexists. exact eq'. }
  exact (proj1 (VIsDefEqU_forallE_inv wf empty_injectivity wg h)).
Qed.

Definition encode b G T x := cover b (classify G T x).
Definition matches U G H T S x y :=
  VIsDefEqCtx E U [] G H /\ SortedEq E U G T S /\ VIsDefEq E U G x y T.

Theorem encode_exact b U G H T S x y :
  VIsDefEqU E U [] (encode b G T x) (encode b H S y) <->
  matches U G H T S x y.
Proof.
  split.
  - intro eq. exact (classified_parts
      (@cover_inv U [] (classify G T x) (classify H S y) b I eq)).
  - intro h. exists prop.
    exact (@cover_map U [] _ _ b I (proj2 (classify_heterogeneous U G H T S x y) h)).
Qed.

Theorem encode_prop b U G H T S x y :
  VIsDefEq E U [] (encode b G T x) (encode b H S y) prop <->
  matches U G H T S x y.
Proof.
  split.
  - intro h. exact (proj1 (encode_exact b U G H T S x y) (ex_intro _ _ h)).
  - intro h.
    exact (@cover_map U [] _ _ b I (proj2 (classify_heterogeneous U G H T S x y) h)).
Qed.

Theorem encode_type b U G T x :
  VHasType E U [] (encode b G T x) prop <->
  VCtxWF E U G /\ VHasType E U G x T.
Proof.
  rewrite <- classify_self.
  exact (iff_trans (encode_prop b U G G T T x x)
    (iff_sym (classify_heterogeneous U G G T T x x))).
Qed.

Theorem encode_proved U G T x :
  VCtxWF E U G -> VHasType E U G x T ->
  VHasType E U [] (taut_proof (classify G T x)) (encode true G T x).
Proof. intros wg h. exact (taut_typed (proj2 (classify_self U G T x) (conj wg h))). Qed.

Theorem encode_refuted U G T x :
  VCtxWF E U G -> VHasType E U G x T ->
  VHasType E U [] (VLam (encode false G T x)
      (VApp (VBVar 0) (vlift (taut_proof (classify G T x)))))
    (strat_probe (encode false G T x)).
Proof.
  intros wg h.
  pose proof (encode_proved wg h) as witness.
  pose proof (proj2 (encode_type false U G T x) (conj wg h)) as ty.
  eapply VHasType_lam; [exact ty|].
  exact (@VHasType_app E U [encode false G T x] _ _
    (vlift (encode true G T x)) strat_bottom
    (@VHasType_bvar E U _ 0 _ (VLookupZero (encode false G T x) []))
    (VIsDefEq_weak (encode false G T x) (VEnvWF_closed wf) witness)).
Qed.

Print Assumptions taut_typed.
Print Assumptions cover_inv.
Print Assumptions encode_exact.
Print Assumptions encode_prop.
Print Assumptions encode_type.
Print Assumptions encode_proved.
Print Assumptions encode_refuted.
