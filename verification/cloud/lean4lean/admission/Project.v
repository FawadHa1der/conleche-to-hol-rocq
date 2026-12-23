(** Read the four signatures and two branch bodies out of the executable
    fixture. The declarative encoding stores complete equations, so this
    small adapter supplies their call sites and result types. It is only
    for the two nullary constructors. It is not an admission check. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory Inductive.
From Joint Require Import ProofBranches Elimination Fixture.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition renamed n := if name_eqb n Fixture.nameF then Branches.nameF else n.

Fixpoint read (ps : list name) (e : expr) : option VExpr :=
  let binary op a b :=
    match read ps a, read ps b with
    | Some x, Some y => Some (op x y)
    | _, _ => None
    end in
  match e with
  | EBVar i => Some (VBVar i)
  | ESort u => option_map VSort (vlevel_of_level ps u)
  | EConst n [] => Some (VConst (renamed n) [])
  | EApp a b => binary VApp a b
  | ELam _ _ a b => binary VLam a b
  | EPi _ _ a b => binary VForallE a b
  | _ => None
  end.

Definition signature (d:declaration) :=
  option_map (fun ty => Build_VConstVal (Build_VConstant (length (decl_params d)) ty)
    (renamed (decl_name d))) (read (decl_params d) (decl_type d)).

Definition equation (ps:list name) (v:VLevel) (r:recursor_rule) :=
  let ctor := VConst (renamed (rule_ctor r)) [] in
  match rule_nfields r, read ps (rule_rhs r) with
  | 0, Some body =>
      Some (Build_VDefEq (length ps) (Elim.bind v (Elim.call (length ps) ctor))
        body (Elim.prod v (Elim.family 2 ctor)))
  | _, _ => None
  end.

Definition project (env:environment) : option VInductDecl :=
  match env with
  | [f;l;r;b] =>
    match signature b, signature l, signature r, signature f, decl_kind_of f with
    | Some B', Some L', Some R', Some F', DRecursor info =>
      match rec_rules info, vc_type (vcv_const F') with
      | [left_rule;right_rule], VForallE (VForallE _ (VSort v)) _ =>
        match equation (decl_params f) v left_rule, equation (decl_params f) v right_rule with
        | Some x, Some y => Some (Build_VInductDecl 0 0
            [Build_VInductiveType B' [L';R']] [F'] [x;y])
        | _, _ => None
        end
      | _, _ => None
      end
    | _, _, _, _, _ => None
    end
  | _ => None
  end.

Definition proposal ps u :=
  let d := recAt u in
  Build_declaration (decl_name d) ps (decl_type d) (decl_value d)
    (decl_kind_of d) (decl_hints d).
Definition block ps u := [proposal ps u;ctorL;ctorR;indB].

Lemma read_type ps u v :
  vlevel_of_level ps u = Some v -> read ps (recTy u) = Some (Elim.recTy v).
Proof. intro e. cbn [recTy motive read]. now rewrite e. Qed.

Lemma read_rhs ps u v i :
  vlevel_of_level ps u = Some v ->
  read ps (rhs u i) = Some (Elim.bind v (VBVar i)).
Proof. intro e. cbn [rhs motive read]. now rewrite e. Qed.

Theorem project_block ps u v :
  vlevel_of_level ps u = Some v ->
  project (block ps u) = Some (Elim.decl (length ps) v).
Proof.
  intro e. unfold block, project, signature, proposal, equation.
  cbn [recAt decl_params decl_type decl_kind_of rec_rules rule_rhs].
  rewrite (read_type e), (read_rhs 1 e), (read_rhs 0 e).
  reflexivity.
Qed.

Theorem project_generated ds :
  derive_inductive fuel [] [] 0 [specB] = Accept ds ->
  project ds = Some (Elim.decl 0 VLZero).
Proof. rewrite derived_B. injection 1 as <-. reflexivity. Qed.

Theorem project_admitted ds :
  admit_inductive fuel [] [indB] [ctorL;ctorR] [recAt LZero] = Accept ds ->
  project ds = Some (Elim.decl 0 VLZero).
Proof. rewrite admitted_B. injection 1 as <-. reflexivity. Qed.

Print Assumptions read_type.
Print Assumptions read_rhs.
Print Assumptions project_block.
Print Assumptions project_generated.
Print Assumptions project_admitted.
