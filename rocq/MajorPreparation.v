(** Source major preparation in the pinned Kernel/Core order: raw K rescue,
    raw structure/And rescue, then normalization/literal conversion only on
    the non-K fallback. Recursive inference/normalization calls are explicit
    callbacks; the source recursion knot and their semantic proofs are separate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockInstall CoreLiterals IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module MajorPreparation.
Import BlockInstallation CoreLiterals IotaExecution.
Record Calls := mkCalls {
  fullOps : CheckerOps;
  inferOnly : Env -> nat -> Expr -> Result Expr
}.
Definition andName := NStr NAnon [65;110;100].
Fixpoint fvarLeaves e : list (nat * Expr) := match e with
  | EFVar i ty => (i,ty)::fvarLeaves ty
  | EApp a b | ELam a b | EForall a b => fvarLeaves a ++ fvarLeaves b
  | ELet ty v b => fvarLeaves ty ++ fvarLeaves v ++ fvarLeaves b
  | EProj _ _ e => fvarLeaves e | _ => [] end.
Fixpoint wscopedB d e := match e with
  | EFVar i ty => (i <? d) && wscopedB i ty
  | EApp a b | ELam a b | EForall a b => wscopedB d a && wscopedB d b
  | ELet ty v b => wscopedB d ty && wscopedB d v && wscopedB d b
  | EProj _ _ e => wscopedB d e | _ => true end.
Definition leafEq (x y : nat * Expr) := (fst x =? fst y) && eqExpr (snd x) (snd y).
Definition scopeAllowed depth fab major := wscopedB depth fab && looseBVarsBounded 0 fab &&
  forallb (fun l => existsb (leafEq l) (fvarLeaves major)) (fvarLeaves fab).
Definition isCtorApp env e := match getAppFn e with
  | EConst c _ => match Env_find env c with Some (CICtor _ _ _) => true | _ => false end
  | _ => false end.
Definition towerSlotsAll env T nF := forallb (fun j => isSome (Env_findProj env T j)) (seq 0 nF).
Definition etaProjs T major nF := map (fun j => EProj T j major) (seq 0 nF).
Definition etaFabArgs T targs major nF := targs ++ etaProjs T major nF.
Definition positiveVerdict o := match o with Some true => true | _ => false end.
Definition entryFireOk entry us :=
  negb (positiveVerdict (UniverseCompare.isEquiv (pe_structSort entry) LZero)) ||
  positiveVerdict (UniverseCompare.isEquiv
    (UniverseCompare.subst (pe_levelParams entry) us (pe_fieldSort entry)) LZero).
Definition andRescueSlots env ctor nP ust := forallb (fun j =>
  match Env_findProj env andName j with
  | Some e => Name_eqb (pe_ctor e) ctor && (pe_numParams e =? nP) &&
      (pe_numFields e =? 2) && entryFireOk e ust
  | None => false end) (seq 0 2).
Definition proofIrrel r env depth a b : Result bool :=
  ta <- inferOnly r env depth a ;;
  tta <- inferOnly r env depth ta ;;
  sa <- opWhnf (fullOps r) env depth tta ;;
  match sa with
  | ESort uT =>
    okA <- liftFueled UniverseMismatch (UniverseCompare.isEquiv uT LZero) ;;
    tb <- inferOnly r env depth b ;;
    ttb <- inferOnly r env depth tb ;;
    sb <- opWhnf (fullOps r) env depth ttb ;;
    match sb with
    | ESort vT => okB <- liftFueled UniverseMismatch (UniverseCompare.isEquiv vT LZero) ;;
        ret (okA && okB)
    | _ => ret false end
  | _ => ret false end.
Definition checkedFabrication mode r env depth tmaj major fab : Result Expr :=
  if scopeAllowed depth fab major then
    tfab <- inferOnly r env depth fab ;;
    eq <- opDefEq (fullOps r) env depth tmaj tfab ;;
    if eq then
      ok <- (if verifiedChecks mode then proofIrrel r env depth fab major else ret true) ;;
      if ok then ret fab else ret major
    else ret major
  else ret major.
Definition majorToCtor mode r env depth (_recName : Name) rules major : Result Expr :=
  if isCtorApp env major then ret major else
  match rules with
  | [rl] => match Env_find env (rr_ctor rl) with
    | Some (CICtor cvj cnP _cnF) => match getAppFn (piResult (cv_type cvj)) with
      | EConst T _ => match Env_find env T with
        | Some (CIInd cvT caps) =>
          if rr_k rl then
            tm <- inferOnly r env depth major ;;
            tmaj <- opWhnf (fullOps r) env depth tm ;;
            match getAppFn tmaj with
            | EConst T' ust =>
              if Name_eqb T' T && (length (cv_lparams cvj) =? length ust) then
                if cnP <=? length (getAppArgs tmaj) then
                  checkedFabrication mode r env depth tmaj major
                    (mkAppN (EConst (rr_ctor rl) ust) (firstn cnP (getAppArgs tmaj)))
                else ret major
              else ret major
            | _ => ret major end
          else if rr_eta rl then
            tm <- inferOnly r env depth major ;;
            tmaj <- opWhnf (fullOps r) env depth tm ;;
            match getAppFn tmaj with
            | EConst T' ust =>
              if Name_eqb T' T && (length (getAppArgs tmaj) =? caps_etaParams caps) &&
                (length ust =? length (cv_lparams cvT)) && capsNeverZero (cv_lparams cvT) ust caps &&
                negb (Name_mem T reservedBasisNames) && negb (Name_mem (caps_etaCtor caps) reservedBasisNames) &&
                towerSlotsAll env T (caps_etaFields caps) then
                let fab := mkAppN (EConst (caps_etaCtor caps) ust)
                  (etaFabArgs T (getAppArgs tmaj) major (caps_etaFields caps)) in
                if scopeAllowed depth fab major then ret fab else ret major
              else ret major
            | _ => ret major end
          else if Name_eqb T andName then
            tm <- inferOnly r env depth major ;;
            tmaj <- opWhnf (fullOps r) env depth tm ;;
            match getAppFn tmaj with
            | EConst T' ust =>
              if Name_eqb T' T && (length (getAppArgs tmaj) =? cnP) &&
                (length (cv_lparams cvj) =? length ust) && andRescueSlots env (rr_ctor rl) cnP ust then
                checkedFabrication mode r env depth tmaj major
                  (mkAppN (EConst (rr_ctor rl) ust)
                    (getAppArgs tmaj ++ [EProj T 0 major;EProj T 1 major]))
              else ret major
            | _ => ret major end
          else ret major
        | _ => ret major end
      | _ => ret major end
    | _ => ret major end
  | _ => ret major end.
Definition prepareMajor mode r env depth recName rules major : Result Expr :=
  if recRuleK rules then
    majorK <- majorToCtor mode r env depth recName rules major ;;
    if isCtorApp env majorK then litMajorToCtor (fullOps r) env depth majorK else ret majorK
  else
    majorE <- (if isStrLit major then ret major else majorToCtor mode r env depth recName rules major) ;;
    if isCtorApp env majorE then ret majorE else
      major0 <- opWhnf (fullOps r) env depth majorE ;;
      major1 <- litMajorToCtor (fullOps r) env depth major0 ;;
      majorToCtor mode r env depth recName rules major1.
Definition runIota mode r env depth e :=
  iotaRec mode (fullOps r) (prepareMajor mode r) env depth e.

Theorem majorToCtor_ctor : forall mode r env depth recName rules major,
  isCtorApp env major = true -> majorToCtor mode r env depth recName rules major = ret major.
Proof. intros; unfold majorToCtor; rewrite H; reflexivity. Qed.
Theorem prepareMajor_ctor : forall mode r env depth recName rules major,
  isCtorApp env major = true -> prepareMajor mode r env depth recName rules major = ret major.
Proof.
  intros mode r env depth recName rules major hc.
  assert (hl : litMajorToCtor (fullOps r) env depth major = ret major).
  { destruct major; try reflexivity; destruct l; discriminate hc. }
  assert (hs : isStrLit major = false).
  { destruct major; try reflexivity; destruct l; [reflexivity|discriminate hc]. }
  unfold prepareMajor; destruct (recRuleK rules).
  - rewrite majorToCtor_ctor by exact hc; cbn [bind ret]; rewrite hc; exact hl.
  - rewrite hs,majorToCtor_ctor by exact hc; cbn [bind ret]; rewrite hc; reflexivity.
Qed.
Theorem failed_K_rescue_stays : forall mode r env depth recName rules major,
  recRuleK rules = true -> majorToCtor mode r env depth recName rules major = ret major ->
  isCtorApp env major = false -> prepareMajor mode r env depth recName rules major = ret major.
Proof. intros; unfold prepareMajor; rewrite H,H0; cbn [bind ret]; now rewrite H1. Qed.
End MajorPreparation.
Print Assumptions MajorPreparation.prepareMajor_ctor.
Print Assumptions MajorPreparation.failed_K_rescue_stays.
