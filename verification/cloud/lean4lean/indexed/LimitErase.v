(** Forget the proof in each recursor application and keep the explicit
    selector index. Promote's two successor computations then suffice for
    both closed iota rules, including the symbolic universe parameter. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank Spectrum WeakHead Conservative Interpret.
From Joint Require Promote NumericLimit.
From Joint Require Import LimitDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module ForgetProof.
Local Abbreviation A := Promote.alpha.
Local Abbreviation D := Promote.E.
Definition source := projection_type A.
Definition target := projection_type (VLSucc A).
Definition family := VLam source Closed.top.
Definition dom := VApp family (VBVar 0).
Definition op := VConst Promote.c [A].
Definition inner := VLam dom (VApp op (VBVar 1)).
Definition elim := VLam source inner.

Lemma source_ok : VIsType D 1 [] source.
Proof.
  exact (@VIsDefEq_isType D 1 [] _ _ _ Promote.wf I
    (@Promote.selector_typed D 1 A 0 (Nat.lt_0_succ 0) (Nat.le_0_l 1))).
Qed.

Lemma family_typed : VHasType D 1 [] family (VForallE source (VSort VLZero)).
Proof.
  destruct source_ok as [u h]. exact (VHasType_lam h (Closed.top_wf D 1 _)).
Qed.

Lemma point_typed i : i <= 1 ->
  VHasType D 1 [] Closed.point (VApp family (projection A i)).
Proof.
  intro hi. pose proof (@Promote.selector_typed D 1 A i (Nat.lt_0_succ 0) hi) as p.
  exact (VDF_defeqDF (VDF_symm (VDF_beta (Closed.top_wf D 1 _) p))
    (Closed.point_wf D 1 [])).
Qed.

Lemma op_typed G : VHasType D 1 G op (VForallE source target).
Proof.
  exact (VHasType_weak0 G (VEnvWF_closed Promote.wf)
    (@Promote.promote_typed D 1 A eq_refl (Nat.lt_0_succ 0))).
Qed.

Lemma inner_typed : VHasType D 1 [source] inner (VForallE dom target).
Proof.
  pose proof (VHasType_app (VHasType_weak0 [source] (VEnvWF_closed Promote.wf) family_typed)
    (@VDF_bvar D 1 _ _ _ (VLookupZero source []))) as t.
  exact (VHasType_lam t (VHasType_app (op_typed _)
    (@VDF_bvar D 1 _ _ _ (VLookupSucc dom (VLookupZero source []))))).
Qed.

Lemma elim_typed : VHasType D 1 [] elim (VForallE source (VForallE dom target)).
Proof. destruct source_ok as [u h]. exact (VHasType_lam h inner_typed). Qed.

Lemma compute i : i <= 1 ->
  VIsDefEq D 1 [] (VApp (VApp elim (projection A i)) Closed.point)
    (projection (VLSucc A) i) target.
Proof.
  intro hi. pose proof (@Promote.selector_typed D 1 A i (Nat.lt_0_succ 0) hi) as p.
  pose proof (point_typed hi) as q.
  pose proof (VDF_beta inner_typed p) as first.
  pose proof (VDF_beta (VHasType_weak0 [VApp family (projection A i)]
    (VEnvWF_closed Promote.wf) (VHasType_app (op_typed []) p)) q) as second.
  pose proof (@Promote.compute_projection 1 A i (Nat.lt_0_succ 0) hi) as last.
  destruct i as [|[|i]]; [| |lia];
    exact (VDF_trans (VDF_appDF first q) (VDF_trans second last)).
Qed.

Definition images c :=
  if name_eqb c nameF then elim
  else if name_eqb c nameB then family else Closed.point.

Lemma closed c : vclosed (images c).
Proof.
  unfold images. destruct (name_eqb c nameF), (name_eqb c nameB); cbn; repeat split; lia.
Qed.

Lemma signatures : realizes E D images.
Proof.
  intros c ci h.
  change ((if name_eqb c nameF then Some (Build_VConstant 1 (fTy a))
    else if name_eqb c nameR then Some (Build_VConstant 1 (rTy a))
    else if name_eqb c nameL then Some (Build_VConstant 1 (lTy a))
    else if name_eqb c nameB then Some (Build_VConstant 1 (bTy a)) else None) = Some ci) in h.
  destruct (name_eqb c nameF) eqn:f.
  - injection h as <-. apply name_eqb_eq in f. subst c. exact elim_typed.
  - destruct (name_eqb c nameR) eqn:r.
    + injection h as <-. apply name_eqb_eq in r. subst c. exact (point_typed (Nat.le_0_l 1)).
    + destruct (name_eqb c nameL) eqn:l.
      * injection h as <-. apply name_eqb_eq in l. subst c. exact (point_typed (le_n 1)).
      * destruct (name_eqb c nameB) eqn:b; [|discriminate].
        injection h as <-. apply name_eqb_eq in b. subst c. exact family_typed.
Qed.

Lemma rules : realizes_rules E D images.
Proof.
  intros df h. change (df = right \/ df = left \/ False) in h.
  destruct h as [->|[->|[]]]; [exact (compute (Nat.le_0_l 1))|exact (compute (le_n 1))].
Qed.
End ForgetProof.

Theorem limit_interpret W G x y T :
  VIsDefEq E W G x y T ->
  let tr := interpret ForgetProof.images in
  VIsDefEq Promote.E W (map tr G) (tr x) (tr y) (tr T).
Proof.
  exact (@interpret_judgment _ ForgetProof.closed _ _ Promote.wf
    ForgetProof.signatures ForgetProof.rules W G x y T).
Qed.

Theorem limit_pure : PureInclusion E Promote.E.
Proof.
  intros W G x y T hg hx hy ht h.
  pose proof (limit_interpret h) as out. cbn zeta in out.
  rewrite (interpret_ctx_free _ hg), (interpret_free _ hx),
    (interpret_free _ hy), (interpret_free _ ht) in out. exact out.
Qed.

(** A witness type for untyped equality may itself use the family
    or the recursor. Translate it along with the derivation. *)
Theorem limit_pure_untyped {W G x y} : Forall constant_free G ->
  constant_free x -> constant_free y ->
  VIsDefEqU E W G x y -> VIsDefEqU Promote.E W G x y.
Proof.
  intros hg hx hy [T h]. pose proof (limit_interpret h) as out. cbn zeta in out.
  rewrite (interpret_ctx_free _ hg), (interpret_free _ hx),
    (interpret_free _ hy) in out. eexists. exact out.
Qed.

Lemma limit_selectors {W v} :
  equal_selectors E W v -> equal_selectors Promote.E W v.
Proof.
  apply limit_pure_untyped; [apply Forall_nil|cbn; tauto|cbn; tauto].
Qed.

Theorem limit_symbolic_fails : ~ equal_selectors E 1 (VLParam 0).
Proof. intro h. exact (NumericLimit.symbolic_fails (limit_selectors h)). Qed.

Theorem selector_bound {W v} :
  vlevel_wf W v -> equal_selectors E W v -> exists n, ceiling v = Some n.
Proof. intros w h. exact (proj1 (NumericLimit.only_numerical w) (limit_selectors h)). Qed.

Print Assumptions ForgetProof.source_ok.
Print Assumptions ForgetProof.family_typed.
Print Assumptions ForgetProof.point_typed.
Print Assumptions ForgetProof.op_typed.
Print Assumptions ForgetProof.inner_typed.
Print Assumptions ForgetProof.elim_typed.
Print Assumptions ForgetProof.compute.
Print Assumptions ForgetProof.closed.
Print Assumptions ForgetProof.signatures.
Print Assumptions ForgetProof.rules.
Print Assumptions limit_interpret.
Print Assumptions limit_pure.
Print Assumptions limit_pure_untyped.
Print Assumptions limit_selectors.
Print Assumptions limit_symbolic_fails.
Print Assumptions selector_bound.
