(** The pinned source's complete weak-head reduction bodies. Recursive core
    calls are explicit, as in CoreFns upstream. This file supplies the actual
    iota, native-Nat, projection and delta operations, rather than phase labels.
    Tying and proving the mutual inference/defeq recursion remains separate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreLiterals CoreNative.
Import ListNotations.
Unset Implicit Arguments.
Module CoreReduction.
Import BlockInstallation.
Record Calls := mkCalls {
  whnfCore : bool -> Env -> nat -> Expr -> Result Expr;
  whnf : Env -> nat -> Expr -> Result Expr;
  infer : Env -> nat -> Expr -> Result Expr;
  defeq : Env -> nat -> Expr -> Expr -> Result bool;
  defeqE : Env -> nat -> Expr -> Expr -> Result bool;
  inferIO : Env -> nat -> Expr -> Result Expr
}.
Definition ensureSort r env depth e : Result Level :=
  e' <- whnf r env depth e ;;
  match e' with ESort u => ret u | _ => fail Invalid FormerSort end.
Definition checkerOps r := mkCheckerOps (infer r) (defeq r) (ensureSort r) (whnf r).
Definition majorCalls r := MajorPreparation.mkCalls (checkerOps r) (inferIO r).
Definition ioView r := mkCalls (whnfCore r) (whnf r) (inferIO r) (defeq r) (defeqE r) (inferIO r).
Definition unfoldDefinition env e := match getAppFn e with
  | EConst n us => match Env_find env n with
    | Some (CIDefn cv value _) =>
      if length us =? length (cv_lparams cv) then
        Some (mkAppN (instantiateLevels (cv_lparams cv) us value) (getAppArgs e)) else None
    | _ => None end
  | _ => None end.
Definition unfoldableHead env e := match getAppFn e with
  | EConst n us => match Env_find env n with
    | Some (CIDefn cv _ _) => length us =? length (cv_lparams cv)
    | _ => false end
  | _ => false end.
Definition headHint env e := match getAppFn e with
  | EConst n _ => match Env_find env n with Some (CIDefn _ _ hint) => hint | _ => HintOpaque end
  | _ => HintOpaque end.
Definition sameConstHeads a b := match a,b with
  | EApp f1 _,EApp f2 _ => match getAppFn f1,getAppFn f2 with
    | EConst n1 _,EConst n2 _ => Name_eqb n1 n2 | _,_ => false end
  | _,_ => false end.
Definition projCert env c (args : list Expr) := match Env_find env c with
  | Some (CICtor cv _ _) => isSome (IotaExecution.peelPis (length args) (cv_type cv))
  | _ => false end.
Definition projCertAt env (verified : bool) c args := if verified then projCert env c args else true.
Definition reduceProjCore mode r env depth sn i c : Result (option Expr) :=
  c' <- CoreLiterals.projLitToCtor (checkerOps r) env depth c ;;
  match Env_findProj env sn i with
  | Some entry => match getAppFn c' with
    | EConst k us => let args := getAppArgs c' in
      if Name_eqb k (pe_ctor entry) && (i <? pe_numFields entry) &&
        (length args =? pe_numParams entry+pe_numFields entry) &&
        (length us =? length (pe_levelParams entry)) && MajorPreparation.entryFireOk entry us then
        if projCertAt env (verifiedChecks mode) k args then
          ret (Some (nth (pe_numParams entry+i) args (EBVar 0))) else ret None
      else ret None
    | _ => ret None end
  | None => ret None end.
Definition whnfCoreBody mode r env cheap depth e : Result Expr := match e with
  | ESort _ | EFVar _ _ | EForall _ _ | ELam _ _ | EConst _ _ | ELit _ => ret e
  | EApp f a =>
    f' <- whnfCore r cheap env depth f ;;
    match f' with
    | ELam _ body => whnfCore r cheap env depth (instantiate1 body a 0)
    | _ => step <- MajorPreparation.runIota mode (majorCalls r) env depth (EApp f' a) ;;
      match step with Some e'' => whnfCore r cheap env depth e'' | None => ret (EApp f' a) end end
  | EProj sn i pe =>
    c <- (if cheap then whnfCore r true env depth pe else whnf r env depth pe) ;;
    step <- reduceProjCore mode r env depth sn i c ;;
    match step with Some e' => whnfCore r cheap env depth e' | None => ret e end
  | ELet _ v b => whnfCore r cheap env depth (instantiate1 b v 0)
  | EBVar _ => fail Unsupported CoreReductionUnsupported end.
Definition whnfStep r env depth (k : Expr -> Result Expr) e : Result Expr :=
  e1 <- whnfCore r false env depth e ;;
  step <- CoreNative.reduceNat (checkerOps r) env depth e1 ;;
  match step with
  | Some e2 => k e2
  | None => match unfoldDefinition env e1 with Some e2 => k e2 | None => ret e1 end end.
Fixpoint whnfLoop r env depth fuel e : Result Expr := match fuel with
  | 0 => fail Internal CoreWhnfLoopFuel
  | S n => whnfStep r env depth (whnfLoop r env depth n) e end.
Definition whnfLoopFuel := Nat.pow 2 62.
Definition whnfCoreLoopFuel := Nat.pow 2 62.
Definition whnfBody r env depth e := whnfLoop r env depth whnfLoopFuel e.

Theorem unfoldable_agrees : forall env e,
  unfoldableHead env e = isSome (unfoldDefinition env e).
Proof.
  intros; unfold unfoldableHead,unfoldDefinition; destruct (getAppFn e); try reflexivity.
  destruct (Env_find env n) as [ci|]; [destruct ci|]; try reflexivity.
  destruct (length l =? length (cv_lparams val)); reflexivity.
Qed.
Theorem beta_body : forall mode r env cheap depth f a A body,
  whnfCore r cheap env depth f = ret (ELam A body) ->
  whnfCoreBody mode r env cheap depth (EApp f a) =
    whnfCore r cheap env depth (instantiate1 body a 0).
Proof. intros; unfold whnfCoreBody; rewrite H; reflexivity. Qed.
Theorem projection_miss_keeps_input : forall mode r env (cheap : bool) depth sn i pe c,
  (if cheap then whnfCore r true env depth pe else whnf r env depth pe) = ret c ->
  reduceProjCore mode r env depth sn i c = ret None ->
  whnfCoreBody mode r env cheap depth (EProj sn i pe) = ret (EProj sn i pe).
Proof. intros; unfold whnfCoreBody; rewrite H; cbn [bind ret]; now rewrite H0. Qed.
Theorem whnfStep_stuck : forall r env depth k e e1,
  whnfCore r false env depth e = ret e1 ->
  CoreNative.reduceNat (checkerOps r) env depth e1 = ret None ->
  unfoldDefinition env e1 = None -> whnfStep r env depth k e = ret e1.
Proof. intros; unfold whnfStep; rewrite H; cbn [bind ret]; rewrite H0; cbn [bind ret]; now rewrite H1. Qed.
Theorem whnfStep_native_before_delta : forall r env depth k e e1 e2,
  whnfCore r false env depth e = ret e1 ->
  CoreNative.reduceNat (checkerOps r) env depth e1 = ret (Some e2) ->
  whnfStep r env depth k e = k e2.
Proof. intros; unfold whnfStep; rewrite H; cbn [bind ret]; now rewrite H0. Qed.
Theorem whnfStep_delta : forall r env depth k e e1 e2,
  whnfCore r false env depth e = ret e1 ->
  CoreNative.reduceNat (checkerOps r) env depth e1 = ret None ->
  unfoldDefinition env e1 = Some e2 -> whnfStep r env depth k e = k e2.
Proof. intros; unfold whnfStep; rewrite H; cbn [bind ret]; rewrite H0; cbn [bind ret]; now rewrite H1. Qed.
End CoreReduction.
Print Assumptions CoreReduction.projection_miss_keeps_input.
Print Assumptions CoreReduction.whnfStep_native_before_delta.
