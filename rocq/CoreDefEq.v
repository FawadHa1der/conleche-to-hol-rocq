(** The pinned source's full definitional-equality body and lazy loops.
    Recursive calls use CoreReduction.Calls; CoreKnot ties them by depth.
    Internal loop exhaustion is an error, never a Boolean verdict. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality LevelCompare BlockInstall CoreLiterals
  CoreNative CoreReduction CoreCertificates.
Import ListNotations.
Unset Implicit Arguments.
Module CoreDefEq.
Import BlockInstallation CoreReduction CoreCertificates CoreLiterals.
Definition eager mode := match mode with ModeVerifiedEager | ModeTrustedEager => true | _ => false end.
Definition toEager mode := match mode with ModeVerified => ModeVerifiedEager | ModeTrusted => ModeTrustedEager | m => m end.
Definition isBoolTrue e := match e with EConst c [] => Name_eqb c CoreNative.boolTrueName | _ => false end.
Definition boolTrueShortcut r env depth a := w <- whnf r env depth a ;; ret (isBoolTrue w).
Definition defeqSpine r env depth a b : Result bool := match getAppFn a,getAppFn b with
  | EConst n us,EConst n' us' =>
    if Name_eqb n n' && (length (getAppArgs a) =? length (getAppArgs b)) then
      match UniverseCompare.isEquivList us us' with
      | Some true => defEqList r env depth (rev (getAppArgs a)) (rev (getAppArgs b))
      | _ => ret false end
    else ret false
  | _,_ => ret false end.
Definition lamsFuel := Nat.pow 2 62.
Definition defeqLamsInner mode r env depth b1 b2 : Result bool :=
  ok <- defeq r env (S depth) b1 b2 ;;
  if ok then if verifiedChecks mode then
    t1 <- infer r env (S depth) b1 ;; t2 <- infer r env (S depth) b2 ;;
    defeq r env (S depth) t1 t2 else ret true else ret false.
Fixpoint defeqLams mode r env fuel depth ty1 body1 ty2 body2 : Result bool :=
  ok <- defeq r env depth ty1 ty2 ;;
  if ok then
    let b1 := instantiate1 body1 (EFVar depth ty2) 0 in
    let b2 := instantiate1 body2 (EFVar depth ty2) 0 in
    match fuel,b1,b2 with
    | S n,ELam A b,ELam A' b' =>
      if eqExpr b1 b2 then ret true else defeqLams mode r env n (S depth) A b A' b'
    | _,_,_ => defeqLamsInner mode r env depth b1 b2 end
  else ret false.
Definition quickDefEq mode r env depth a b : Result (option bool) :=
  if eqExpr a b then ret (Some true) else match a,b with
  | ESort u,ESort v => ok <- liftFueled UniverseMismatch (UniverseCompare.isEquiv u v) ;; ret (Some ok)
  | ELit l1,ELit l2 => ret (Some (if literal_eq_dec l1 l2 then true else false))
  | EForall ty1 body1,EForall ty2 body2 =>
    ok <- defeq r env depth ty1 ty2 ;;
    if ok then ob <- defeq r env (S depth)
      (instantiate1 body1 (EFVar depth ty2) 0) (instantiate1 body2 (EFVar depth ty2) 0) ;;
      ret (Some ob) else ret (Some false)
  | ELam ty1 body1,ELam ty2 body2 =>
    ok <- defeqLams mode r env lamsFuel depth ty1 body1 ty2 body2 ;; ret (Some ok)
  | _,_ => ret None end.
Definition isNatZero e := match e with
  | ELit (LitNat 0) => true | EConst c [] => Name_eqb c natZeroName | _ => false end.
Definition isLit e := match e with ELit _ => true | _ => false end.
Definition natPred e := match e with
  | ELit (LitNat (S n)) => Some (ELit (LitNat n))
  | EApp (EConst c []) x => if Name_eqb c natSuccName then Some x else None | _ => None end.
Definition defeqOffset r env depth a b : Result (option bool) :=
  if isNatZero a && isNatZero b then ret (Some true) else
  if isLit a && isLit b then ret None else match natPred a,natPred b with
  | Some x,Some y => ok <- defeq r env depth x y ;; ret (Some ok) | _,_ => ret None end.
Definition headIsProj e := match getAppFn e with EProj _ _ _ => true | _ => false end.
Definition tryUnfoldProjApp r env depth e : Result (option Expr) :=
  if headIsProj e then e' <- whnfCore r false env depth e ;;
    ret (if eqExpr e' e then None else Some e') else ret None.
Inductive DeltaStep := Cont (a b : Expr) | Eq | Diff | Unknown.
Definition deltaQuick mode r env depth a b : Result DeltaStep :=
  q <- quickDefEq mode r env depth a b ;;
  ret (match q with Some true => Eq | Some false => Diff | None => Cont a b end).
Definition hintLt a b := match a,b with
  | _,HintOpaque | HintAbbrev,_ => false
  | HintOpaque,_ | _,HintAbbrev => true
  | HintRegular h,HintRegular h' => h <? h' end.
Definition sameRegular a b := match a,b with HintRegular h,HintRegular h' => h =? h' | _,_ => false end.
Definition deltaLeft mode r env depth a b : Result DeltaStep := match unfoldDefinition env a with
  | Some a2 => a3 <- whnfCore r true env depth a2 ;; deltaQuick mode r env depth a3 b
  | None => ret Unknown end.
Definition deltaRight mode r env depth a b : Result DeltaStep := match unfoldDefinition env b with
  | Some b2 => b3 <- whnfCore r true env depth b2 ;; deltaQuick mode r env depth a b3
  | None => ret Unknown end.
Definition deltaBoth mode r env depth a b : Result DeltaStep := match unfoldDefinition env a,unfoldDefinition env b with
  | Some a2,Some b2 => a3 <- whnfCore r true env depth a2 ;;
    b3 <- whnfCore r true env depth b2 ;; deltaQuick mode r env depth a3 b3
  | _,_ => ret Unknown end.
Definition lazyDeltaStep mode r env depth a b : Result DeltaStep :=
  match unfoldableHead env a,unfoldableHead env b with
  | false,false => ret Unknown
  | true,false => bp <- tryUnfoldProjApp r env depth b ;;
    match bp with Some b2 => deltaQuick mode r env depth a b2 | None => deltaLeft mode r env depth a b end
  | false,true => ap <- tryUnfoldProjApp r env depth a ;;
    match ap with Some a2 => deltaQuick mode r env depth a2 b | None => deltaRight mode r env depth a b end
  | true,true => let ha := headHint env a in let hb := headHint env b in
    if hintLt hb ha then deltaLeft mode r env depth a b else
    if hintLt ha hb then deltaRight mode r env depth a b else
    same <- (if sameRegular ha hb && sameConstHeads a b then defeqSpine r env depth a b else ret false) ;;
    if same then ret Eq else deltaBoth mode r env depth a b end.
Inductive LazyRes := Verdict (v : bool) | Stuck (a b : Expr).
Definition defeqLoopFuel := Nat.pow 2 62.
(** The common internal fuel diagnostic is normalized by ErrorSite; its
    classification (Internal) is preserved. Distinct source display strings
    are a frontend diagnostic obligation, not a comparison verdict. *)
Fixpoint lazyDeltaReduction mode r env depth fuel a b : Result LazyRes := match fuel with
  | 0 => fail Internal CoreWhnfLoopFuel
  | S n => off <- defeqOffset r env depth a b ;;
    match off with Some v => ret (Verdict v) | None =>
    an <- (if eager mode || (negb (hasFvar a) && negb (hasFvar b)) then
      CoreNative.reduceNat (checkerOps r) env depth a else ret None) ;;
    match an with Some a2 => v <- defeq r env depth a2 b ;; ret (Verdict v) | None =>
    bn <- (if eager mode || (negb (hasFvar a) && negb (hasFvar b)) then
      CoreNative.reduceNat (checkerOps r) env depth b else ret None) ;;
    match bn with Some b2 => v <- defeq r env depth a b2 ;; ret (Verdict v) | None =>
    q <- lazyDeltaStep mode r env depth a b ;;
    match q with Cont a' b' => lazyDeltaReduction mode r env depth n a' b'
      | Eq => ret (Verdict true) | Diff => ret (Verdict false) | Unknown => ret (Stuck a b) end end end end end.
Fixpoint lazyDeltaProjReduction mode r env depth sn i fuel a b : Result bool := match fuel with
  | 0 => fail Internal CoreWhnfLoopFuel
  | S n => q <- lazyDeltaStep mode r env depth a b ;;
    match q with
    | Cont a' b' => lazyDeltaProjReduction mode r env depth sn i n a' b'
    | Eq => ret true
    | Diff | Unknown => x <- reduceProjCore mode r env depth sn i a ;;
      match x with
      | Some x => y <- reduceProjCore mode r env depth sn i b ;;
        match y with Some y => defeq r env depth x y | None => defeq r env depth a b end
      | None => defeq r env depth a b end end end.
Definition defeqProjPair mode r env depth a b : Result bool := match a,b with
  | EProj s1 i1 e1,EProj s2 i2 e2 => if Name_eqb s1 s2 && (i1 =? i2)
    then lazyDeltaProjReduction mode r env depth s1 i1 defeqLoopFuel e1 e2 else ret false
  | _,_ => ret false end.
Definition defeqStuck mode r env depth a b : Result bool := match a,b with
  | ELit (LitStr st),EApp (EConst cO []) x =>
    if Name_eqb cO stringOfListName && strLitSupported env then
      defeq r env depth (strLitToConstructor st) b else stuckIrrel r env depth a b
  | EApp (EConst cO []) x,ELit (LitStr st) =>
    if Name_eqb cO stringOfListName && strLitSupported env then
      defeq r env depth a (strLitToConstructor st) else stuckIrrel r env depth a b
  | EFVar i _,EFVar j _ => if i =? j then ret true else stuckIrrel r env depth a b
  | EConst n us,EConst n' us' => if Name_eqb n n' then
    eq <- liftFueled UniverseMismatch (UniverseCompare.isEquivList us us') ;;
    if eq then ret true else stuckIrrel r env depth a b
    else stuckIrrel r env depth a b
  | EApp _ _,EApp _ _ =>
    if length (getAppArgs a) =? length (getAppArgs b) then
      eh <- defeq r env depth (getAppFn a) (getAppFn b) ;;
      if eh then es <- defEqList r env depth (getAppArgs a) (getAppArgs b) ;;
        if es then ret true else stuckIrrel r env depth a b
      else stuckIrrel r env depth a b
    else stuckIrrel r env depth a b
  | ELam ty body,_ => ok <- etaCert mode r env depth ty body b ;;
    if ok then ret true else stuckIrrel r env depth a b
  | _,ELam ty body => ok <- etaCert mode r env depth ty body a ;;
    if ok then ret true else stuckIrrel r env depth a b
  | _,_ => stuckIrrel r env depth a b end.
Definition defeqBody mode r env depth a b : Result bool :=
  if eqExpr a b then ret true else
  bt <- (if isBoolTrue b && (eager mode || negb (hasFvar a)) then boolTrueShortcut r env depth a else ret false) ;;
  if bt then ret true else
  q <- quickDefEq mode r env depth a b ;;
  match q with Some v => ret v | None =>
  pi <- propIrrel r env depth a b ;; if pi then ret true else
  a' <- whnfCore r true env depth a ;; b' <- whnfCore r true env depth b ;;
  q' <- quickDefEq mode r env depth a' b' ;;
  match q' with Some v => ret v | None =>
  lazy <- lazyDeltaReduction mode r env depth defeqLoopFuel a' b' ;;
  match lazy with Verdict v => ret v | Stuck a1 b1 =>
  pp <- defeqProjPair mode r env depth a1 b1 ;; if pp then ret true else
  if negb (headIsProj a1) && negb (headIsProj b1) then defeqStuck mode r env depth a1 b1 else
  a2 <- whnfCore r false env depth a1 ;; b2 <- whnfCore r false env depth b1 ;;
  if eqExpr a2 a1 && eqExpr b2 b1 then defeqStuck mode r env depth a1 b1
    else defeq r env depth a2 b2 end end end.

Theorem syntactic_fast_path : forall mode r env depth a,
  defeqBody mode r env depth a a = ret true.
Proof. intros; unfold defeqBody; assert (eqExpr a a = true) by (apply eqExpr_true; reflexivity); now rewrite H. Qed.
Theorem lams_zero_still_checks : forall mode r env depth ty1 body1 ty2 body2,
  defeq r env depth ty1 ty2 = ret true ->
  defeqLams mode r env 0 depth ty1 body1 ty2 body2 =
    defeqLamsInner mode r env depth (instantiate1 body1 (EFVar depth ty2) 0)
      (instantiate1 body2 (EFVar depth ty2) 0).
Proof. intros; cbn [defeqLams]; now rewrite H. Qed.
Theorem delta_zero_is_error : forall mode r env depth a b,
  lazyDeltaReduction mode r env depth 0 a b = fail Internal CoreWhnfLoopFuel.
Proof. reflexivity. Qed.
Theorem no_same_regular_abbrevs : sameRegular HintAbbrev HintAbbrev = false.
Proof. reflexivity. Qed.
Theorem offsets_skip_literal_pairs : forall r env depth m n,
  isNatZero (ELit (LitNat m)) && isNatZero (ELit (LitNat n)) = false ->
  defeqOffset r env depth (ELit (LitNat m)) (ELit (LitNat n)) = ret None.
Proof. intros; unfold defeqOffset; now rewrite H. Qed.
End CoreDefEq.
Print Assumptions CoreDefEq.syntactic_fast_path.
Print Assumptions CoreDefEq.lams_zero_still_checks.
