(** Read the generated dependent recursor and both equations. The
    one universe parameter belongs to the family, including in the
    proposal whose motive takes values in the successor universe. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax SemanticModel TypingLemmas EnvDeclTheory Inductive.
From Joint Require Import CallReader LimitGate LimitDecl LimitTelescope.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Check the minor against the result index in the constructor's own
    signature, instantiated in the recursor's universe context. *)
Definition matches_minor ps owner c r j minor :=
  let us := map LParam ps in
  match subst_levels (decl_params c) us (decl_type c) with
  | EApp head i =>
    name_eqb (decl_name c) (rule_ctor r) && Nat.eqb (rule_nfields r) 0 &&
    expr_eqb head (EConst owner us) &&
    expr_eqb minor (EApp (EApp (EBVar j) i) (EConst (rule_ctor r) us))
  | _ => false
  end.

Definition matches_branch m l r rule :=
  match rule_rhs rule with
  | ELam _ _ m' (ELam _ _ l' (ELam _ _ r' _)) =>
    expr_eqb m m' && expr_eqb l l' && expr_eqb r r'
  | _ => false
  end.

Definition aligned b c d f x y :=
  let ps := decl_params f in
  let head := EConst (decl_name b) (map LParam ps) in
  match subst_levels (decl_params b) (map LParam ps) (decl_type b), decl_type f with
  | EPi _ _ i (ESort _),
    EPi _ _ (EPi _ _ i' (EPi _ _ t (ESort _)) as m)
      (EPi _ _ l (EPi _ _ r (EPi _ _ i'' (EPi _ _ t' cod)))) =>
    expr_eqb i i' && expr_eqb i i'' &&
    expr_eqb t (EApp head (EBVar 0)) && expr_eqb t t' &&
    expr_eqb cod (EApp (EApp (EBVar 4) (EBVar 1)) (EBVar 0)) &&
    matches_minor ps (decl_name b) c x 0 l &&
    matches_minor ps (decl_name b) d y 1 r &&
    matches_branch m l r x && matches_branch m l r y
  | _, _ => false
  end.

(** The constructor is nullary. After inserting the actual index and
    major into the codomain, only the motive and two minors remain free.
    Close those three binders using the domains in the recursor type. *)
Definition equation ps c f rule :=
  let n := length ps in
  let us := vlevel_params n in
  match vinstL us (vcv_type c), vcv_type f,
        CallReader.read ps 0 (rule_rhs rule) with
  | VApp _ i, VForallE m (VForallE l (VForallE r
      (VForallE _ (VForallE _ cod)))), Some body =>
    let major := VConst (vcv_name c) us in
    let rec := VConst (vcv_name f) us in
    let start := VApp (VApp (VApp rec (VBVar 2)) (VBVar 1)) (VBVar 0) in
    let lhs := VApp (VApp start i) major in
    let ty := vinst0 (vinst cod i 1) major in
    Some (Build_VDefEq n (VLam m (VLam l (VLam r lhs))) body
      (VForallE m (VForallE l (VForallE r ty))))
  | _, _, _ => None
  end.

Definition project (ds : environment) :=
  match ds with
  | [f;c;d;b] =>
    match signature b, signature c, signature d, signature f, decl_kind_of f with
    | Some B', Some L', Some R', Some F',
      DRecursor (Build_recursor_data [owner] 0 1 1 2 [x;y] false false) =>
      if name_eqb owner (decl_name b) && name_eqb (decl_name f) (rec_name owner) &&
         Nat.eqb (vcv_uvars B') 1 && Nat.eqb (vcv_uvars L') 1 &&
         Nat.eqb (vcv_uvars R') 1 && Nat.eqb (vcv_uvars F') 1 &&
         aligned b c d f x y then
        match equation (decl_params f) L' F' x, equation (decl_params f) R' F' y with
        | Some p, Some q => Some (Build_VInductDecl (vcv_uvars B') 0
            [Build_VInductiveType B' [L';R']] [F'] [p;q])
        | _, _ => None
        end
      else None
    | _, _, _, _, _ => None
    end
  | _ => None
  end.

Theorem actual : project LimitGate.block = Some (LimitTelescope.decl VLZero).
Proof. reflexivity. Qed.

Theorem project_generated n ds :
  build n = Accept ds -> project ds = Some (LimitTelescope.decl VLZero).
Proof.
  rewrite generated. destruct (2 <=? n); [|discriminate].
  injection 1 as <-. exact actual.
Qed.

Theorem project_admitted n recs ds :
  attempt n recs = Accept ds -> project ds = Some (LimitTelescope.decl VLZero).
Proof. intro h. rewrite (proj2 (recursors_forced h)). exact actual. Qed.

(** The same adapter reads a higher motive. LimitGate.rejected rules
    out this proposal at every fuel. *)
Theorem project_raised :
  project [raised;ctorL;ctorR;indB] = Some (LimitTelescope.decl (VLSucc a)).
Proof. reflexivity. Qed.

Theorem controls :
  project [small;ctorR;ctorL;indB] = None /\
  project [observer;ctorL;ctorR;indB] = None /\
  project [recursor [alpha] (LimitGate.recTy LZero) (branch (LSucc u) 1)
    (branch LZero 0);ctorL;ctorR;indB] = None.
Proof. repeat split; reflexivity. Qed.

Print Assumptions actual.
Print Assumptions project_generated.
Print Assumptions project_admitted.
Print Assumptions project_raised.
Print Assumptions controls.
