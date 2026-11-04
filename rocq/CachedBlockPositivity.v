(** CheckCM positivity traversal: constructor normalization, nested
    containers, root and outside classes share the caller's cache state. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity
  SourceIndex CachedState CachedDeclarationChecks CachedBlockOps CachedBlockInstall.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockPositivity.
Import BlockInstallation BlockPositivity CachedState CachedBlockOps CachedBlockInstall.
Module B:=InductiveBlocks.
Local Open Scope cached_block_scope.
Definition nestInstType ctx hi key:=CachedDeclarationChecks.lift(BlockPositivity.nestInstType ctx hi key).
Definition nestGroupCtors ctx np cs:=CachedDeclarationChecks.lift(BlockPositivity.nestGroupCtors ctx np cs).
Definition nestGrowGroup ctx hi us ds cs grp:=CachedDeclarationChecks.lift(BlockPositivity.nestGrowGroup ctx hi us ds cs grp).
Definition nestUniform ctx css:=CachedDeclarationChecks.lift(BlockPositivity.nestUniform ctx css).
Definition blockNestCtx p cvs find:=CachedDeclarationChecks.lift(BlockPositivity.blockNestCtx p cvs find).
Definition Walk := list NestHole -> nat -> nat -> Expr -> NestState -> CheckCM (NestFieldKind * (Expr * NestState)).
Fixpoint nestFields (rec : Walk) prog base n j cur st : CheckCM (list NestFieldKind * (list Expr * (Expr * NestState))) :=
  match n with 0 => ret ([],([], (cur,st))) | S n =>
    match cur with EForall a b =>
      q <- rec prog (base+j) 0 a st ;;
      qs <- nestFields rec prog base n (S j) (instantiate1 b (EFVar (base+j) a) 0) (snd (snd q)) ;;
      ret (fst q::fst qs,(fst (snd q)::fst (snd qs),snd (snd qs)))
    | _ => fail Invalid CtorTelescope end end.
Fixpoint nestCtors ctx ops env (rec : Expr -> Walk) prog hi us ds names holes cs st :
  CheckCM (list (list NestFieldKind * Expr) * NestState) :=
  match cs with [] => ret ([],st) | (cv,nf)::cs =>
    guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels ;;
    crest <- unwrap Invalid ContainerParameters (nestCrest names us ds holes (instantiateLevels (cv_lparams cv) us (cv_type cv))) ;;
    ty <- opInfer ops env hi crest ;; opEnsureSort ops env hi ty ;;
    q <- nestFields (rec crest) prog hi nf 0 crest st ;;
    let '(ks,(nds,(cur,st))) := q in
    guard (negb (existsb (fun i => negb (kindOrdinary (nth i ks Ordinary)) &&
      structUsedLater (closeTelescope nds hi cur) 0 i) (seq 0 nf))) Invalid DependentRecursiveField ;;
    guard (nestResHead cur && forallb (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi x)) (getAppArgs cur)) Invalid CtorReturn ;;
    let st := mkNestState (stateKeys st) (stateActive st) (stateCtorNfs st ++ [nestCtorNf ctx prog hi us ds cv nds cur]) in
    qs <- nestCtors ctx ops env rec prog hi us ds names holes cs st ;;
    ret ((ks,closeTelescope nds hi cur)::fst qs,snd qs) end.
Definition nestFrame ctx ops env (rec : Walk) prog hi us ds np grp st : CheckCM NestState :=
  opInfer ops env hi (mkAppN (EConst (fst (hd (NAnon,ESort LZero) grp)) us) ds) ;;
  let prog' := rev (map (fun p => mkNestHole (mkNestKey (fst p) us ds) hi) grp) ++ prog in
  cs <- nestGroupCtors ctx np (map fst grp) ;;
  q <- nestCtors ctx ops env (fun _ => rec) prog' (hi+length grp) us ds (map fst grp)
    (mapIdx (fun i p => EFVar (hi+i) (snd p)) grp) cs st ;; ret (snd q).
Definition nestContNew ctx ops env rec prog kb n us ds np cty st : CheckCM (NestFieldKind * NestState) :=
  let wp := nestWalkStack ctx prog ds in
  grp <- nestGrowGroup ctx (hiAt ctx (length wp)) us ds (nestFrameMates ctx n) [(n,cty)] ;;
  let act := stateActive st in
  let st := mkNestState (stateKeys st) (map (fun p => mkNestKey (fst p) us ds) grp ++ act) (stateCtorNfs st) in
  st <- nestFrame ctx ops env rec wp (hiAt ctx (length wp)) us ds np grp st ;;
  ret (Nested (negb (kb =? 0)),mkNestState
    (if rootParams ctx ds then nestAcceptGroup us ds grp (stateKeys st) else stateKeys st)
    act (stateCtorNfs st)).
Definition nestContKey ctx ops env rec prog kb n us ds np cty st : CheckCM (NestFieldKind * NestState) :=
  if existsb (keyEq (mkNestKey n us ds)) (stateActive st) then fail Invalid ActiveContainer
  else if rootParams ctx ds && existsb (keyEq (mkNestKey n us ds)) (stateKeys st) then ret (Nested (negb (kb =? 0)),st)
  else nestContNew ctx ops env rec prog kb n us ds np cty st.
Definition nestCont ctx ops env rec prog kb n us args st : CheckCM (NestFieldKind * NestState) :=
  q <- unwrap Invalid NonValidOccurrence (nestContainer ctx n) ;;
  guard (negb ((length args <? fst q) || negb (forallb
    (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (length prog)) x)) (skipn (fst q) args)))) Invalid NonValidOccurrence ;;
  guard (negb (Name_eqb n quotName)) Invalid NonValidOccurrence ;;
  guard (forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? hiAt ctx (length prog))) (firstn (fst q) args)) Invalid ContainerLocalVariable ;;
  ni <- nestInstType ctx (hiAt ctx (length prog)) (mkNestKey n us (firstn (fst q) args)) ;;
  guard (length args =? fst q + fst ni) Invalid ContainerArity ;;
  nestContKey ctx ops env rec prog kb n us (firstn (fst q) args) (fst q) (snd ni) st.
Fixpoint nestPos ops env ctx fuel : Walk :=
  match fuel with 0 => fun _ _ _ _ _ => fail Unsupported PositivityFuel
  | S fuel => fun prog dep kb e st =>
    let hi := hiAt ctx (length prog) in
    w <- opWhnf ops env dep e ;;
    if negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi w) then
      ret (Ordinary,((if nestOcc (ctxNames ctx) (ctxNumParams ctx) hi e then w else e),st))
    else match w with
    | EForall a b =>
      guard (negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi a)) Invalid NegativeOccurrence ;;
      q <- nestPos ops env ctx fuel prog (S dep) (S kb) (instantiate1 b (EFVar dep a) 0) st ;;
      ret (fst q,(EForall a (abstract1 (fst (snd q)) dep 0),snd (snd q)))
    | _ => let args := getAppArgs w in
      match getAppFn w with
      | EFVar i _ =>
        h <- unwrap Invalid NonValidOccurrence (nestHoleAt ctx prog i) ;;
        guard (forallb (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi x)) args &&
          (length args + length (keyArgs (holeKey h)) =? nestArity ctx (keyName (holeKey h)))) Invalid NonValidOccurrence ;;
        ret ((if i <? hiAt ctx 0 then (if kb =? 0 then Recursive (i-ctxNumParams ctx) else Reflexive (i-ctxNumParams ctx)) else InProgress),(w,st))
      | EConst n us =>
        guard (negb (Name_mem n (ctxNames ctx))) Invalid NonValidOccurrence ;;
        q <- nestCont ctx ops env (nestPos ops env ctx fuel) prog kb n us args st ;; ret (fst q,(w,snd q))
      | _ => fail Invalid NonValidOccurrence end end end.
Fixpoint nestRoot ops env ctx holes css st : CheckCM (list (list (list NestFieldKind * Expr)) * NestState) :=
  match css with [] => ret ([],st) | cs::css =>
    q <- nestCtors ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) [] (hiAt ctx 0)
      (map LParam (ctxLps ctx)) (ctxParams ctx) (ctxNames ctx) holes cs st ;;
    qs <- nestRoot ops env ctx holes css (snd q) ;; ret (fst q::fst qs,snd qs) end.
Fixpoint nestSeeds ops env ctx seeds st : CheckCM NestState :=
  match seeds with [] => ret st | (key,np)::ks =>
    let fuel := fold_left (fun a d => Nat.max a (whnfWalkFuel d)) (keyArgs key) fuelSlack in
    q <- nestInstType ctx (hiAt ctx 0) key ;;
    r <- nestContKey ctx ops env (nestPos ops env ctx fuel) [] 0 (keyName key) (keyLevels key) (keyArgs key) np (snd q) st ;;
    nestSeeds ops env ctx ks (snd r) end.
Definition nestedBlockPositivity ops env ctx css : CheckCM NestedPositivity :=
  holes <- unwrap Internal MissingHole (nestHoles ctx) ;;
  nestUniform ctx css ;;
  q <- nestRoot ops env ctx holes css emptyState ;;
  ret (mkNestedPositivity (stateKeys (snd q)) (map (map fst) (fst q))
    (map (map snd) (fst q)) (stateCtorNfs (snd q))).
Fixpoint checkAbsCtorSorts ops env ctx (cs : list (ConstantVal * nat)) (os : list (list NestFieldKind * Expr)) : CheckCM unit :=
  match cs,os with c::cs,o::os =>
    guard (allLevelParamsDefined (ctxLps ctx) (snd o)) Internal UndeclaredLevel ;;
    xq <- unwrap Internal CtorTelescope (openPisAtFvars (snd c) (snd o) (hiAt ctx 0)) ;;
    checkStructFieldSortsI ops env (B.levelIsProp (ctxSort ctx)) false (ctxSort ctx) (hiAt ctx 0) (fst xq) [] (snd c) ;;
    checkAbsCtorSorts ops env ctx cs os
  | _,_ => ret tt end.
Fixpoint checkAbsCtorSortsAll ops env ctx css oss : CheckCM unit :=
  match css,oss with cs::css,os::oss => checkAbsCtorSorts ops env ctx cs os ;; checkAbsCtorSortsAll ops env ctx css oss
  | _,_ => ret tt end.
Definition checkBlockPositivity ops env find p cvs css : CheckCM (list (list (list NestFieldKind)) * (list (list Expr) * NestState)) :=
  q <- blockNestCtx p cvs find ;;
  let '(ctx,holes) := q in
  nestUniform ctx css ;;
  r <- nestRoot ops env ctx holes css emptyState ;;
  checkAbsCtorSortsAll ops env ctx css (fst r) ;;
  ret (map (map fst) (fst r),(map (map snd) (fst r),snd r)).
End CachedBlockPositivity.
