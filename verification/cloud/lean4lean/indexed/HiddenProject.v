(** The unindexed case uses the same reader and metadata checks.
    Here the last argument of the recursor is just the major. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax SemanticModel TypingLemmas EnvDeclTheory Inductive.
From Joint Require Import Singleton IndexedProject HiddenDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition hidden_aligned b c f rhs :=
  match decl_type b, decl_type c, decl_type f, rhs with
  | ESort _, EPi _ _ a head,
    EPi _ _ (EPi _ _ t (ESort _) as m)
      (EPi _ _ (EPi _ _ a' r as h) (EPi _ _ t' v)),
    ELam _ _ m' (ELam _ _ h' (ELam _ _ a'' _)) =>
      let x := EBVar 0 in
      let major := EApp (EConst (decl_name c) []) x in
      expr_eqb head (EConst (decl_name b) []) &&
      expr_eqb t head && expr_eqb t t' &&
      expr_eqb v (EApp (EBVar 2) x) &&
      expr_eqb a a' && expr_eqb r (EApp (EBVar 1) major) &&
      expr_eqb m m' && expr_eqb h h' && expr_eqb a a''
  | _, _, _, _ => false
  end.

Definition hidden_equation (c f : VConstVal) rhs :=
  match vcv_type c, vcv_type f with
  | VForallE a (VConst _ []), VForallE m (VForallE h (VForallE _ cod)) =>
      let u := vcv_uvars f in
      let rec := VConst (vcv_name f) (vlevel_params u) in
      let major := VApp (VConst (vcv_name c) []) (VBVar 0) in
      let lhs := VApp (VApp (VApp rec (VBVar 2)) (VBVar 1)) major in
      let ty := vinst0 (vliftN 1 1 cod) major in
      Some (Build_VDefEq u (VLam m (VLam h (VLam a lhs))) rhs
        (VForallE m (VForallE h (VForallE a ty))))
  | _, _ => None
  end.

Definition project_hidden := project_with 0 hidden_aligned hidden_equation.

Lemma hidden_proposal large :
  project_hidden [recAt Hidden large; constructor_at Hidden; family Hidden] =
  Some (HiddenDecl.decl (if large then 1 else 0) (if large then VLParam 0 else VLZero)).
Proof. destruct large; reflexivity. Qed.

Theorem hidden_generated n env :
  build n Hidden = Accept env ->
  project_hidden env = Some (HiddenDecl.decl 0 VLZero).
Proof.
  rewrite generated. destruct (2 <=? n); [|discriminate].
  injection 1 as <-. exact (hidden_proposal false).
Qed.

Theorem hidden_admitted n recs env :
  admit_inductive n [] [family Hidden] [constructor_at Hidden] recs = Accept env ->
  project_hidden env = Some (HiddenDecl.decl 0 VLZero).
Proof.
  intro h. destruct (recursors_forced h) as [_ ->]. exact (hidden_proposal false).
Qed.

Theorem separate_cases w large :
  project [recAt Hidden large; constructor_at Hidden; family Hidden] = None /\
  project_hidden [recAt (source w) large; constructor_at (source w); family (source w)] = None.
Proof. destruct w, large; split; reflexivity. Qed.

Print Assumptions hidden_proposal.
Print Assumptions hidden_generated.
Print Assumptions hidden_admitted.
Print Assumptions separate_cases.
