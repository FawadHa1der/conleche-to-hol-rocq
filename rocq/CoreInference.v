(** Source inference at the full and infer-only grades. The shared cases are
    factored without changing call order; the three grade-sensitive cases are
    exactly lambda, application and let. Recursive calls are supplied by the
    core knot. This file proves execution facts, not yet the knot's semantics. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals MajorPreparation
  CoreReduction ListInstantiation.
Import ListNotations.
Unset Implicit Arguments.
Module CoreInference.
Import BlockInstallation CoreReduction.
Definition eagerReduceName := NStr NAnon [101;97;103;101;114;82;101;100;117;99;101].
Definition isEagerReduce e := match e with
  | EApp (EApp (EConst c _) _) _ => Name_eqb c eagerReduceName | _ => false end.
Definition defeqArg r env depth a ta ty :=
  if isEagerReduce a then defeqE r env depth ta ty else defeq r env depth ta ty.
Definition unknownConstError {A} n : Result A :=
  fail (if Name_eqb n sorryAxName then Unsupported else Invalid) UnresolvedConstant.
Definition typeAt entry us targs pe :=
  ListInstantiation.instantiateList
    (instantiateLevels (pe_levelParams entry) us (pe_body entry)) (pe::rev targs) 0.
Definition inferProjection env sn i pe te : Result Expr := match getAppFn te with
  | EConst T us => match Env_findProj env T i with
    | Some entry =>
      if Name_eqb T sn && (length (getAppArgs te) =? pe_numParams entry) &&
        (length us =? length (pe_levelParams entry)) then
        guard (MajorPreparation.entryFireOk entry us) Invalid LargePropElimination ;;
        ret (typeAt entry us (getAppArgs te) pe)
      else fail Unsupported MissingContainer
    | None => fail Unsupported MissingContainer end
  | _ => fail Unsupported MissingContainer end.
Definition body (full : bool) r env depth e : Result Expr := match e with
  | ESort u => ret (ESort (LSucc u))
  | EFVar idx ty => if idx <? depth then ret ty else fail Invalid FreeVariable
  | EConst n us => match Env_find env n with
    | None => unknownConstError n
    | Some ci => let cv := toConstantVal ci in
      guard (length us =? length (cv_lparams cv)) Invalid ContainerLevels ;;
      ret (instantiateLevels (cv_lparams cv) us (cv_type cv)) end
  | ELit (LitNat _) => if CoreLiterals.natLitSupported env then ret (EConst natName [])
      else fail Invalid UnresolvedConstant
  | ELit (LitStr _) => if CoreLiterals.strLitSupported env then ret (EConst CoreLiterals.stringName [])
      else fail Unsupported UnresolvedConstant
  | EForall ty b =>
    tyType <- infer r env depth ty ;;
    u <- ensureSort r env depth tyType ;;
    bt <- infer r env (S depth) (instantiate1 b (EFVar depth ty) 0) ;;
    v <- ensureSort r env (S depth) bt ;;
    ret (ESort (LIMax u v))
  | ELam ty b =>
    (if full then tyType <- infer r env depth ty ;; ensureSort r env depth tyType ;; ret tt
      else ret tt) ;;
    bt <- infer r env (S depth) (instantiate1 b (EFVar depth ty) 0) ;;
    ret (EForall ty (abstract1 bt depth 0))
  | EApp f a =>
    tf <- infer r env depth f ;;
    tf' <- whnf r env depth tf ;;
    match tf' with
    | EForall ty b =>
      (if full then ta <- infer r env depth a ;;
        eq <- defeqArg r env depth a ta ty ;; guard eq Invalid ParameterMismatch else ret tt) ;;
      ret (instantiate1 b a 0)
    | _ => fail Invalid FormerTelescope end
  | EProj sn i pe =>
    te <- infer r env depth pe ;; te' <- whnf r env depth te ;;
    inferProjection env sn i pe te'
  | ELet ty v b =>
    (if full then tyType <- infer r env depth ty ;; ensureSort r env depth tyType ;;
      tv <- infer r env depth v ;; eq <- defeq r env depth tv ty ;;
      guard eq Invalid ParameterMismatch else ret tt) ;;
    infer r env depth (instantiate1 b v 0)
  | EBVar _ => fail Unsupported CoreReductionUnsupported end.
Definition inferBody := body true.
Definition inferBodyIO := body false.

Theorem eager_argument_uses_eager : forall r env depth us t a ta ty,
  defeqArg r env depth (EApp (EApp (EConst eagerReduceName us) t) a) ta ty =
  defeqE r env depth ta ty.
Proof. reflexivity. Qed.
Theorem io_lambda : forall r env depth ty b,
  inferBodyIO r env depth (ELam ty b) =
  (bt <- infer r env (S depth) (instantiate1 b (EFVar depth ty) 0) ;;
    ret (EForall ty (abstract1 bt depth 0))).
Proof. reflexivity. Qed.
Theorem io_let : forall r env depth ty v b,
  inferBodyIO r env depth (ELet ty v b) = infer r env depth (instantiate1 b v 0).
Proof. reflexivity. Qed.
Theorem io_application : forall r env depth f a tf ty b,
  infer r env depth f = ret tf -> whnf r env depth tf = ret (EForall ty b) ->
  inferBodyIO r env depth (EApp f a) = ret (instantiate1 b a 0).
Proof. intros; unfold inferBodyIO,body; rewrite H; cbn [bind ret]; now rewrite H0. Qed.
Theorem full_application : forall r env depth f a tf ty b ta,
  infer r env depth f = ret tf -> whnf r env depth tf = ret (EForall ty b) ->
  infer r env depth a = ret ta -> defeqArg r env depth a ta ty = ret true ->
  inferBody r env depth (EApp f a) = ret (instantiate1 b a 0).
Proof.
  intros; unfold inferBody,body; rewrite H; cbn [bind ret]; rewrite H0;
  cbn [bind ret]; rewrite H1; cbn [bind ret]; now rewrite H2.
Qed.
Theorem full_application_checks_argument : forall r env depth f a tf ty b ta,
  infer r env depth f = ret tf -> whnf r env depth tf = ret (EForall ty b) ->
  infer r env depth a = ret ta -> defeqArg r env depth a ta ty = ret false ->
  inferBody r env depth (EApp f a) = fail Invalid ParameterMismatch.
Proof.
  intros; unfold inferBody,body; rewrite H; cbn [bind ret]; rewrite H0;
  cbn [bind ret]; rewrite H1; cbn [bind ret]; now rewrite H2.
Qed.
Theorem projection_accepts : forall env sn i pe te T us entry,
  getAppFn te = EConst T us -> Env_findProj env T i = Some entry ->
  Name_eqb T sn = true -> length (getAppArgs te) = pe_numParams entry ->
  length us = length (pe_levelParams entry) -> MajorPreparation.entryFireOk entry us = true ->
  inferProjection env sn i pe te = ret (typeAt entry us (getAppArgs te) pe).
Proof.
  intros; unfold inferProjection; rewrite H,H0,H1,H2,H3,!Nat.eqb_refl;
  cbn [andb]; unfold guard; now rewrite H4.
Qed.
Theorem free_variable_scope : forall full r env depth i ty,
  body full r env depth (EFVar i ty) =
    if i <? depth then ret ty else fail Invalid FreeVariable.
Proof. reflexivity. Qed.
Example sorry_use_declines : forall full r env depth,
  Env_find env sorryAxName = None ->
  body full r env depth (EConst sorryAxName []) = fail Unsupported UnresolvedConstant.
Proof. intros; cbn [body]; rewrite H; reflexivity. Qed.
End CoreInference.
Print Assumptions CoreInference.full_application_checks_argument.
Print Assumptions CoreInference.projection_accepts.
