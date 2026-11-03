(** Exact declaration-shape guards and literal helpers from Kernel/CoreDefs.
    String literals are lists of Unicode scalar values after the scanner's
    normalization. Guards accept the declaration's own level parameter names. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax CoreLiteralGuards BlockInstall.
Import ListNotations.
Module CoreLiterals.
Include CoreLiteralGuards.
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
