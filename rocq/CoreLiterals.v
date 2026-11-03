(** Exact declaration-shape guards and literal helpers from Kernel/CoreDefs.
    String literals are lists of Unicode scalar values after the scanner's
    normalization. Guards accept the declaration's own level parameter names. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax BlockInstall.
Import ListNotations.
Module CoreLiterals.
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
Definition litToCtorIfNat env e := match e with
  | ELit (LitNat n) => if natLitSupported env then natLitToConstructor n else e | _ => e end.
Definition rawNatLit e := match e with
  | ELit (LitNat n) => Some n
  | EConst c [] => if Name_eqb c natZeroName then Some 0 else None | _ => None end.
Definition isStrLit e := match e with ELit (LitStr _) => true | _ => false end.
Definition litMajorToCtor ops env depth e := match e with
  | ELit (LitStr s) => if strLitSupported env then BlockInstallation.opWhnf ops env depth (strLitToConstructor s)
      else BlockInstallation.ret e
  | _ => BlockInstallation.ret (litToCtorIfNat env e) end.
Definition projLitToCtor ops env depth e := match e with
  | ELit (LitStr s) => if strLitSupported env then BlockInstallation.opWhnf ops env depth (strLitToConstructor s)
      else BlockInstallation.ret e
  | _ => BlockInstallation.ret e end.
Theorem installed_nat_supported : forall env, natLitSupported (BasisSyntax.natInstalledEnv env) = true.
Proof. intros; reflexivity. Qed.
Theorem monoType_spec : forall cv ty,
  monoType cv ty = true <-> cv_lparams cv = [] /\ cv_type cv = ty.
Proof.
  intros [n ps T] ty; unfold monoType; simpl; destruct ps; simpl; [rewrite eqExpr_true; intuition|split; [discriminate|intros [h _]; discriminate]].
Qed.
Theorem oneLevelType_spec : forall ci ty,
  oneLevelType (Some ci) ty = true <->
  exists p, cv_lparams (toConstantVal ci) = [p] /\ cv_type (toConstantVal ci) = ty p.
Proof.
  intros ci ty; unfold oneLevelType.
  destruct (cv_lparams (toConstantVal ci)) as [|p [|q ps]] eqn:hp.
  - split; [discriminate|intros [x [h _]]; discriminate].
  - rewrite eqExpr_true; split; [intro h; exists p; auto|intros [x [h ht]]; inversion h; subst; exact ht].
  - split; [discriminate|intros [x [h _]]; discriminate].
Qed.
Example alternate_nil_parameter : forall p,
  listNilTyOk (Some (CICtor (mkConstantVal listNilName [p] (listNilTy p)) 1 0)) = true.
Proof. intro p; apply oneLevelType_spec; exists p; auto. Qed.
Example forged_nat_axiom_rejected : natIndOk (Some (CIAxiom (toConstantVal BasisSyntax.natRaw))) = false.
Proof. reflexivity. Qed.
End CoreLiterals.
Print Assumptions CoreLiterals.installed_nat_supported.
Print Assumptions CoreLiterals.oneLevelType_spec.
