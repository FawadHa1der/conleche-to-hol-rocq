(** Pure signature guards shared by literal inference and declaration error routing.
    The definitions are exactly those in Kernel/CoreDefs.lean. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality.
Import ListNotations.
Module CoreLiteralGuards.
Definition stringName := NStr NAnon [83;116;114;105;110;103].
Definition eqExpr a b := if expr_eq_dec a b then true else false.
Lemma eqExpr_true : forall a b, eqExpr a b = true <-> a=b.
Proof. intros; unfold eqExpr; destruct (expr_eq_dec a b); intuition discriminate. Qed.
Definition monoType cv ty := match cv_lparams cv with [] => eqExpr (cv_type cv) ty | _ => false end.
Definition natIndOk ci := match ci with Some (CIInd cv _) => monoType cv (ESort (LSucc LZero)) | _ => false end.
Definition natZeroOk ci := match ci with Some (CICtor cv _ _) => monoType cv (EConst natName []) | _ => false end.
Definition natSuccOk ci := match ci with Some (CICtor cv _ _) =>
  monoType cv (EForall (EConst natName []) (EConst natName [])) | _ => false end.
Definition natLitSupported env := natIndOk (Env_find env natName) &&
  natZeroOk (Env_find env natZeroName) && natSuccOk (Env_find env natSuccName).
Definition monoConstType ci ty := match ci with Some ci => monoType (toConstantVal ci) ty | None => false end.
Definition stringTyOk ci := monoConstType ci (ESort (LSucc LZero)).
Definition charTyOk := stringTyOk.
Definition listTy p := EForall (ESort (LSucc (LParam p))) (ESort (LSucc (LParam p))).
Definition listNilTy p := EForall (ESort (LSucc (LParam p))) (EApp (EConst listName [LParam p]) (EBVar 0)).
Definition listConsTy p := EForall (ESort (LSucc (LParam p)))
  (EForall (EBVar 0) (EForall (EApp (EConst listName [LParam p]) (EBVar 1))
    (EApp (EConst listName [LParam p]) (EBVar 2)))).
Definition oneLevelType ci ty := match ci with
  | Some ci => match cv_lparams (toConstantVal ci) with
    | [p] => eqExpr (cv_type (toConstantVal ci)) (ty p) | _ => false end
  | None => false end.
Definition listTyOk ci := oneLevelType ci listTy.
Definition listNilTyOk ci := oneLevelType ci listNilTy.
Definition listConsTyOk ci := oneLevelType ci listConsTy.
Definition charOfNatTyOk ci := monoConstType ci (EForall (EConst natName []) (EConst charName [])).
Definition stringOfListTyOk ci := monoConstType ci
  (EForall (EApp (EConst listName [LZero]) (EConst charName [])) (EConst stringName [])).
Definition strLitSupported env := natLitSupported env && stringTyOk (Env_find env stringName) &&
  stringOfListTyOk (Env_find env stringOfListName) && listTyOk (Env_find env listName) &&
  listNilTyOk (Env_find env listNilName) && listConsTyOk (Env_find env listConsName) &&
  charTyOk (Env_find env charName) && charOfNatTyOk (Env_find env charOfNatName).
Fixpoint hasStrLit e := match e with
  | ELit (LitStr _) => true | EFVar _ ty | EProj _ _ ty => hasStrLit ty
  | EApp a b | ELam a b | EForall a b => hasStrLit a || hasStrLit b
  | ELet a b c => hasStrLit a || hasStrLit b || hasStrLit c | _ => false end.
End CoreLiteralGuards.
