(** Source equality certificates. All speculative inference is infer-only;
    lambda/eta certification alone uses full inference where upstream does. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality LevelCompare BlockInstall
  IotaExecution MajorPreparation CoreReduction PropRead.
Import ListNotations.
Unset Implicit Arguments.
Module CoreCertificates.
Import BlockInstallation CoreReduction.
Definition proofIrrel r := MajorPreparation.proofIrrel (majorCalls r).
Definition propIrrel r env depth a b : Result bool :=
  if PropRead.notProofFast env a || PropRead.notProofFast env b then ret false else
  if PropRead.isProofFast env a && PropRead.isProofFast env b then ret true else
  proofIrrel r env depth a b.
Definition defEqList r := IotaExecution.defEqList (checkerOps r).
Fixpoint namesEq xs ys := match xs,ys with
  | [],[] => true | x::xs,y::ys => Name_eqb x y && namesEq xs ys | _,_ => false end.
Definition etaCtorShape env a := match getAppFn a with
  | EConst c _ => match Env_find env c with
    | Some (CICtor _ np nf) => length (getAppArgs a) =? np+nf | _ => false end
  | _ => false end.
Definition structEtaCertWith r env depth a b wtb : Result bool := match getAppFn a with
  | EConst c us => match Env_find env c with
    | Some (CICtor cvc cnP cnF) =>
      if length (getAppArgs a) =? cnP+cnF then match getAppFn wtb with
      | EConst T us' => match Env_find env T with
        | Some (CIInd cvT caps) =>
          if caps_eta caps && Name_eqb (caps_etaCtor caps) c &&
            negb (Name_mem T reservedBasisNames) && negb (Name_mem c reservedBasisNames) &&
            (length (getAppArgs wtb) =? caps_etaParams caps) &&
            (length us' =? length (cv_lparams cvT)) &&
            namesEq (cv_lparams cvc) (cv_lparams cvT) &&
            MajorPreparation.towerSlotsAll env T (caps_etaFields caps) then
            ul <- liftFueled UniverseMismatch (UniverseCompare.isEquivList us us') ;;
            if ul then
              ps <- defEqList r env depth (firstn (caps_etaParams caps) (getAppArgs a)) (getAppArgs wtb) ;;
              if ps then defEqList r env depth (skipn (caps_etaParams caps) (getAppArgs a))
                (MajorPreparation.etaProjs T b (caps_etaFields caps)) else ret false
            else ret false
          else ret false
        | _ => ret false end
      | _ => ret false end else ret false
    | _ => ret false end
  | _ => ret false end.
Definition structEtaCert r env depth a b : Result bool :=
  if etaCtorShape env a then
    tb <- inferIO r env depth b ;; wtb <- whnf r env depth tb ;;
    structEtaCertWith r env depth a b wtb else ret false.
Definition structUnitCert r env depth a b : Result bool :=
  ta <- inferIO r env depth a ;; wta <- whnf r env depth ta ;;
  match getAppFn wta with
  | EConst T us' => match Env_find env T with
    | Some (CIInd cvT caps) =>
      if caps_unitlike caps && negb (Name_mem T reservedBasisNames) &&
        (length (getAppArgs wta) =? caps_unitParams caps) &&
        (length us' =? length (cv_lparams cvT)) then
        tb <- inferIO r env depth b ;; wtb <- whnf r env depth tb ;;
        match wtb with EForall _ _ => ret false | _ => defeq r env depth wta wtb end
      else ret false
    | _ => ret false end
  | _ => ret false end.
Definition ioNeutral e := match getAppFn e with ELam _ _ | ELet _ _ _ | EBVar _ => false | _ => true end.
Definition etaCert mode r env depth ty1 body1 b : Result bool :=
  if ioNeutral b then
    tb <- inferIO r env depth b ;; wtb <- whnf r env depth tb ;;
    match wtb with
    | EForall ty2 cod2 =>
      eq <- defeq r env depth ty2 ty1 ;;
      if eq then
        eb <- defeq r env (S depth) (instantiate1 body1 (EFVar depth ty1) 0)
          (EApp b (EFVar depth ty1)) ;;
        if eb then
          if verifiedChecks mode then
            bt <- infer r env (S depth) (instantiate1 body1 (EFVar depth ty1) 0) ;;
            defeq r env (S depth) bt (instantiate1 cod2 (EFVar depth ty1) 0)
          else ret true
        else ret false
      else ret false
    | _ => ret false end
  else ret false.
Definition stuckIrrel r env depth a b : Result bool :=
  ea <- structEtaCert r env depth a b ;; if ea then ret true else
  eb <- structEtaCert r env depth b a ;; if eb then ret true else
  eu <- structUnitCert r env depth a b ;; if eu then ret true else
  proofIrrel r env depth a b.

Theorem no_eta_inference_before_shape : forall r env depth a b,
  etaCtorShape env a = false -> structEtaCert r env depth a b = ret false.
Proof. intros; unfold structEtaCert; now rewrite H. Qed.
Theorem no_eta_for_non_neutral : forall mode r env depth ty body b,
  ioNeutral b = false -> etaCert mode r env depth ty body b = ret false.
Proof. intros; unfold etaCert; now rewrite H. Qed.
Theorem prop_fast_rejects_before_inference : forall r env depth a b,
  PropRead.notProofFast env a || PropRead.notProofFast env b = true ->
  propIrrel r env depth a b = ret false.
Proof. intros; unfold propIrrel; now rewrite H. Qed.
Theorem prop_fast_accepts_before_inference : forall r env depth a b,
  PropRead.isProofFast env a = true -> PropRead.isProofFast env b = true ->
  propIrrel r env depth a b = ret true.
Proof.
  intros; pose proof (PropRead.fast_arms_exclusive env a) as ha;
  pose proof (PropRead.fast_arms_exclusive env b) as hb.
  rewrite H,andb_true_r in ha; rewrite H0,andb_true_r in hb.
  unfold propIrrel; now rewrite ha,hb,H,H0.
Qed.
Theorem eta_verified_checks_body_type : forall r env depth ty1 body1 b ty2 cod2 tb bt,
  ioNeutral b = true -> inferIO r env depth b = ret tb ->
  whnf r env depth tb = ret (EForall ty2 cod2) ->
  defeq r env depth ty2 ty1 = ret true ->
  defeq r env (S depth) (instantiate1 body1 (EFVar depth ty1) 0) (EApp b (EFVar depth ty1)) = ret true ->
  infer r env (S depth) (instantiate1 body1 (EFVar depth ty1) 0) = ret bt ->
  etaCert ModeVerified r env depth ty1 body1 b =
    defeq r env (S depth) bt (instantiate1 cod2 (EFVar depth ty1) 0).
Proof.
  intros; unfold etaCert; rewrite H,H0; cbn [bind ret]; rewrite H1;
  cbn [bind ret]; rewrite H2; cbn [bind ret]; rewrite H3;
  cbn [bind ret verifiedChecks]; now rewrite H4.
Qed.
End CoreCertificates.
Print Assumptions CoreCertificates.eta_verified_checks_body_type.
