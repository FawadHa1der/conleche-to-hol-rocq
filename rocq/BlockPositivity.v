(** The source uniform positivity walk, including nested container frames.
    Source: Kernel/Inductives/Positivity.lean. Lists implement the source's
    arrays in insertion order. Memoization is an execution optimization;
    this module ports the pure functions whose source equalities justify it.
    The model monotonicity/accessibility theorem is a separate obligation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall.
Import ListNotations.
Unset Implicit Arguments.
Module BlockPositivity.
Import BlockInstallation.
Module B := InductiveBlocks.
Record NestKey := mkNestKey { keyName : Name; keyLevels : list Level; keyArgs : list Expr }.
Record NestHole := mkNestHole { holeKey : NestKey; holeBase : nat }.
Inductive NestFieldKind := Ordinary | Recursive (target : nat) | Reflexive (target : nat)
  | InProgress | Nested (refl : bool).
Definition kindOrdinary k := match k with Ordinary => true | _ => false end.
Definition kindFlat k := match k with Ordinary | Recursive _ | Reflexive _ => true | _ => false end.
Definition nestKindsFlat := forallb (forallb (forallb kindFlat)).
Record NestCtorNf := mkNestCtorNf {
  nfCtor : Name; nfLevels : list Level; nfArgs : list Expr; nfType : Expr
}.
Record NestCtx := mkNestCtx {
  ctxNames : list Name; ctxLps : list Name; ctxNumParams : nat; ctxNumIndices : list nat;
  ctxParams : list Expr; ctxSort : Level; ctxFind : Name -> option ConstantInfo
}.
Record NestState := mkNestState {
  stateKeys : list NestKey; stateActive : list NestKey; stateCtorNfs : list NestCtorNf
}.
Definition emptyState := mkNestState [] [] [].
Record NestedPositivity := mkNestedPositivity {
  positiveKeys : list NestKey; positiveKinds : list (list (list NestFieldKind));
  positiveNormals : list (list Expr); positiveCtorNfs : list NestCtorNf
}.
Definition keyEq a b := Name_eqb (keyName a) (keyName b) &&
  B.levelListEq (keyLevels a) (keyLevels b) && exprListEq (keyArgs a) (keyArgs b).
Definition hiAt ctx nf := ctxNumParams ctx + length (ctxNames ctx) + nf.
Fixpoint nestOcc names lo hi e :=
  match e with
  | EFVar i _ => (lo <=? i) && (i <? hi)
  | EConst n _ => Name_mem n names
  | EApp a b | ELam a b | EForall a b => nestOcc names lo hi a || nestOcc names lo hi b
  | ELet ty v b => nestOcc names lo hi ty || nestOcc names lo hi v || nestOcc names lo hi b
  | EProj _ _ e => nestOcc names lo hi e
  | _ => false end.
Fixpoint instPisWith args e :=
  match args,e with [] ,_ => Some e
  | a::args,EForall _ body => instPisWith args (instantiate1 body a 0)
  | _,_ => None end.
Fixpoint exprDepth e :=
  match e with
  | EApp a b | ELam a b | EForall a b => S (Nat.max (exprDepth a) (exprDepth b))
  | ELet a b c => S (Nat.max (Nat.max (exprDepth a) (exprDepth b)) (exprDepth c))
  | EProj _ _ e => S (exprDepth e) | _ => 1 end.
Definition fuelSlack := 1024.
Definition whnfWalkFuel e := exprDepth e + fuelSlack.
Fixpoint bvarBound e :=
  match e with
  | EBVar i => S i
  | EApp a b => Nat.max (bvarBound a) (bvarBound b)
  | ELam a b | EForall a b => Nat.max (bvarBound a) (Nat.pred (bvarBound b))
  | ELet a b c => Nat.max (Nat.max (bvarBound a) (bvarBound b)) (Nat.pred (bvarBound c))
  | EProj _ _ e => bvarBound e | _ => 0 end.
Fixpoint fvarRange e :=
  match e with
  | EFVar i _ => S i
  | EApp a b | ELam a b | EForall a b => Nat.max (fvarRange a) (fvarRange b)
  | ELet a b c => Nat.max (Nat.max (fvarRange a) (fvarRange b)) (fvarRange c)
  | EProj _ _ e => fvarRange e | _ => 0 end.
Fixpoint hasLooseBVar i e :=
  match e with
  | EBVar j => i =? j
  | EApp a b => hasLooseBVar i a || hasLooseBVar i b
  | ELam a b | EForall a b => hasLooseBVar i a || hasLooseBVar (S i) b
  | ELet a b c => hasLooseBVar i a || hasLooseBVar i b || hasLooseBVar (S i) c
  | EProj _ _ e => hasLooseBVar i e | _ => false end.
Definition structUsedLater cty np j :=
  match B.stripPis (np+j+1) cty with Some (_,rest) => hasLooseBVar 0 rest | None => false end.
Definition nestCtorEntry c ci : option B.RawCtor :=
  match ci with CICtor cv np nf =>
    match B.stripPis (np+nf) (cv_type cv) with Some (_,body) =>
      match getAppFn body with EConst n _ => if Name_eqb n c then Some (cv,(np,nf)) else None
      | _ => None end | None => None end | _ => None end.
Fixpoint filterMap {A D} (f : A -> option D) xs :=
  match xs with [] => [] | x::xs => match f x with Some y => y::filterMap f xs | None => filterMap f xs end end.
Definition optionBind {A D} (o : option A) (f : A -> option D) := match o with Some x => f x | None => None end.
Definition nestContainer ctx c : option (nat * list (ConstantVal * nat)) :=
  match ctxFind ctx c with Some (CIInd _ caps) =>
    let cs := filterMap (fun n => optionBind (ctxFind ctx n) (nestCtorEntry c)) (caps_ctors caps) in
    match cs with [] => Some (caps_nparams caps,[])
    | (_, (np,_))::_ => Some (np,map (fun c => (fst c,snd (snd c))) cs) end
  | _ => None end.
Definition rootHoles ctx := map (fun n => mkNestHole (mkNestKey n (map LParam (ctxLps ctx)) (ctxParams ctx)) (ctxNumParams ctx)) (ctxNames ctx).
Definition nestHoleAt ctx prog i :=
  if ctxNumParams ctx <=? i then nth_error (rootHoles ctx ++ rev prog) (i-ctxNumParams ctx) else None.
Fixpoint replaceFVars f e :=
  match e with
  | EFVar i ty => match f i with Some x => x | None => e end
  | EApp a b => EApp (replaceFVars f a) (replaceFVars f b)
  | ELam a b => ELam (replaceFVars f a) (replaceFVars f b)
  | EForall a b => EForall (replaceFVars f a) (replaceFVars f b)
  | ELet a b c => ELet (replaceFVars f a) (replaceFVars f b) (replaceFVars f c)
  | EProj s i e => EProj s i (replaceFVars f e) | _ => e end.
Fixpoint nestHoleImg ctx prog i :=
  match prog with
  | [] => if (ctxNumParams ctx <=? i) && (i <? hiAt ctx 0) then
      Some (mkAppN (EConst (nth (i-ctxNumParams ctx) (ctxNames ctx) NAnon) (map LParam (ctxLps ctx))) (ctxParams ctx)) else None
  | h::prog => if i =? hiAt ctx (length prog) then
      Some (mkAppN (EConst (keyName (holeKey h)) (keyLevels (holeKey h)))
        (map (replaceFVars (nestHoleImg ctx prog)) (keyArgs (holeKey h))))
    else nestHoleImg ctx prog i end.
Fixpoint phApp b e n :=
  match e,n with
  | EConst c us,0 => Some (c,us)
  | EApp f (EFVar j _),S n => if j =? b+n then phApp b f n else None
  | _,_ => None end.
Definition appHole (f : Name -> list Level -> option Expr) b n e : option Expr := optionBind (phApp b e n) (fun q => f (fst q) (snd q)).
Fixpoint replaceApps f b n e :=
  match e with
  | EApp a x => match appHole f b n e with Some h => h | None => EApp (replaceApps f b n a) (replaceApps f b n x) end
  | EConst c us => match appHole f b n e with Some h => h | None => e end
  | ELam t body => ELam (replaceApps f b n t) (replaceApps f b n body)
  | EForall t body => EForall (replaceApps f b n t) (replaceApps f b n body)
  | ELet t v body => ELet (replaceApps f b n t) (replaceApps f b n v) (replaceApps f b n body)
  | EProj s i x => EProj s i (replaceApps f b n x) | _ => e end.
Definition nestPhs n := map (fun i => EFVar i (ESort LZero)) (seq 0 n).
Definition nestCanonSub names us n c v :=
  if B.levelListEq v us then option_map (fun m => EFVar (n+m) (ESort LZero)) (B.findNameIdx names c) else None.
Definition nestCanonCrest names us n cty :=
  option_map (replaceApps (nestCanonSub names us n) 0 n) (instPisWith (nestPhs n) cty).
Definition nestKeyMap (ds holes : list Expr) i := if i <? length ds then nth_error ds i else nth_error holes (i-length ds).
Definition nestCrest names us ds holes cty :=
  option_map (replaceFVars (nestKeyMap ds holes)) (nestCanonCrest names us (length ds) cty).
Definition nestInstType ctx hi key : Result (nat * Expr) :=
  cv <- unwrap Internal MissingContainer (match ctxFind ctx (keyName key) with Some (CIInd cv _) => Some cv | _ => None end) ;;
  guard (length (keyLevels key) =? length (cv_lparams cv)) Invalid ContainerLevels ;;
  guard (isSome (B.stripPis (length (keyArgs key)) (cv_type cv))) Invalid ContainerParameters ;;
  ty <- unwrap Invalid ContainerParameters (instPisWith (keyArgs key) (instantiateLevels (cv_lparams cv) (keyLevels key) (cv_type cv))) ;;
  s <- unwrap Invalid ContainerSort (match snd (B.piBinders ty) with ESort s => Some s | _ => None end) ;;
  guard (negb (existsb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi) (fst (B.piBinders ty)))) Invalid ContainerIndex ;;
  ok <- liftFueled UniverseMismatch (UniverseCompare.isEquiv s (ctxSort ctx)) ;;
  guard ok Invalid UniverseMismatch ;; ret (length (fst (B.piBinders ty)),ty).
Definition nestResHead e := match getAppFn e with EFVar _ _ => true | _ => false end.
Definition Walk := list NestHole -> nat -> nat -> Expr -> NestState -> Result (NestFieldKind * (Expr * NestState)).
Fixpoint nestFields (rec : Walk) prog base n j cur st : Result (list NestFieldKind * (list Expr * (Expr * NestState))) :=
  match n with 0 => ret ([],([], (cur,st))) | S n =>
    match cur with EForall a b =>
      q <- rec prog (base+j) 0 a st ;;
      qs <- nestFields rec prog base n (S j) (instantiate1 b (EFVar (base+j) a) 0) (snd (snd q)) ;;
      ret (fst q::fst qs,(fst (snd q)::fst (snd qs),snd (snd qs)))
    | _ => fail Invalid CtorTelescope end end.
Definition nestCtorNf ctx prog hi us ds cv nds cur :=
  mkNestCtorNf (cv_name cv) us (map (replaceFVars (nestHoleImg ctx prog)) ds)
    (replaceFVars (nestHoleImg ctx prog) (closeTelescope nds hi cur)).
Fixpoint nestCtors ctx ops env (rec : Expr -> Walk) prog hi us ds names holes cs st :
  Result (list (list NestFieldKind * Expr) * NestState) :=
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
Fixpoint nestGroupCtors ctx np cs : Result (list (ConstantVal * nat)) :=
  match cs with [] => ret [] | c::cs =>
    q <- unwrap Invalid NonValidOccurrence (nestContainer ctx c) ;;
    guard ((fst q =? np) || (length (snd q) =? 0)) Invalid ContainerParameters ;;
    rest <- nestGroupCtors ctx np cs ;; ret (snd q ++ rest) end.
Definition nestBlockOf ctx c := match ctxFind ctx c with Some (CIInd _ caps) => caps_all caps | _ => [] end.
Definition eraseNameDups names := fold_left (fun acc n => if Name_mem n acc then acc else acc++[n]) names [].
Definition nestFrameMates ctx c := filter (fun n => negb (Name_eqb n c)) (eraseNameDups (nestBlockOf ctx c)).
Definition nestArity ctx c := match ctxFind ctx c with Some (CIInd cv _) => length (fst (B.piBinders (cv_type cv))) | _ => 0 end.
Fixpoint nestGrowGroup ctx hi us ds cs grp : Result (list (Name * Expr)) :=
  match cs with [] => ret grp | c::cs =>
    q <- nestInstType ctx hi (mkNestKey c us ds) ;; nestGrowGroup ctx hi us ds cs (grp++[(c,snd q)]) end.
Fixpoint nestAcceptGroup us ds (grp : list (Name * Expr)) keys :=
  match grp with [] => keys | (c,_)::rest =>
    let k := mkNestKey c us ds in
    nestAcceptGroup us ds rest (if existsb (keyEq k) keys then keys else keys++[k]) end.
Definition mapIdx {A D} (f : nat -> A -> D) (xs : list A) := map (fun p => f (fst p) (snd p)) (combine (seq 0 (length xs)) xs).
Definition nestFrame ctx ops env (rec : Walk) prog hi us ds np grp st : Result NestState :=
  opInfer ops env hi (mkAppN (EConst (fst (hd (NAnon,ESort LZero) grp)) us) ds) ;;
  let prog' := rev (map (fun p => mkNestHole (mkNestKey (fst p) us ds) hi) grp) ++ prog in
  cs <- nestGroupCtors ctx np (map fst grp) ;;
  q <- nestCtors ctx ops env (fun _ => rec) prog' (hi+length grp) us ds (map fst grp)
    (mapIdx (fun i p => EFVar (hi+i) (snd p)) grp) cs st ;; ret (snd q).
Definition rootParams ctx ds := forallb (fun x => fvarRange x <=? hiAt ctx 0) ds.
Definition nestWalkStack ctx (prog : list NestHole) ds := if rootParams ctx ds then [] else prog.
Definition nestContNew ctx ops env rec prog kb n us ds np cty st : Result (NestFieldKind * NestState) :=
  let wp := nestWalkStack ctx prog ds in
  grp <- nestGrowGroup ctx (hiAt ctx (length wp)) us ds (nestFrameMates ctx n) [(n,cty)] ;;
  let act := stateActive st in
  let st := mkNestState (stateKeys st) (map (fun p => mkNestKey (fst p) us ds) grp ++ act) (stateCtorNfs st) in
  st <- nestFrame ctx ops env rec wp (hiAt ctx (length wp)) us ds np grp st ;;
  ret (Nested (negb (kb =? 0)),mkNestState
    (if rootParams ctx ds then nestAcceptGroup us ds grp (stateKeys st) else stateKeys st)
    act (stateCtorNfs st)).
Definition nestContKey ctx ops env rec prog kb n us ds np cty st : Result (NestFieldKind * NestState) :=
  if existsb (keyEq (mkNestKey n us ds)) (stateActive st) then fail Invalid ActiveContainer
  else if rootParams ctx ds && existsb (keyEq (mkNestKey n us ds)) (stateKeys st) then ret (Nested (negb (kb =? 0)),st)
  else nestContNew ctx ops env rec prog kb n us ds np cty st.
Definition nestCont ctx ops env rec prog kb n us args st : Result (NestFieldKind * NestState) :=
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
Fixpoint optionMapM {A D} (f : A -> option D) xs : option (list D) :=
  match xs with [] => Some [] | x::xs => optionBind (f x) (fun y => option_map (cons y) (optionMapM f xs)) end.
Definition nestHoles ctx := optionMapM (fun mm =>
  match ctxFind ctx (nth mm (ctxNames ctx) NAnon) with
  | Some (CIInd cv _) => option_map (EFVar (ctxNumParams ctx+mm)) (instPisWith (ctxParams ctx) (cv_type cv))
  | _ => None end) (seq 0 (length (ctxNames ctx))).
Definition nestRootCanon ctx cv := nestCanonCrest (ctxNames ctx) (map LParam (ctxLps ctx)) (ctxNumParams ctx)
  (instantiateLevels (cv_lparams cv) (map LParam (ctxLps ctx)) (cv_type cv)).
Fixpoint piDomsOcc names lo hi n e := match n,e with
  | S n,EForall d b => nestOcc names lo hi d || piDomsOcc names lo hi n b | _,_ => false end.
Definition nestUniformOk ctx cv :=
  negb (piDomsOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx 0) (ctxNumParams ctx) (cv_type cv)) &&
  match nestRootCanon ctx cv with Some crest => negb (nestOcc (ctxNames ctx) 0 0 crest) | None => false end.
Definition nestUniform ctx (css : list (list (ConstantVal * nat))) := guard (forallb (forallb (fun c => nestUniformOk ctx (fst c))) css) Invalid UniformOccurrence.
Fixpoint nestRoot ops env ctx holes css st : Result (list (list (list NestFieldKind * Expr)) * NestState) :=
  match css with [] => ret ([],st) | cs::css =>
    q <- nestCtors ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) [] (hiAt ctx 0)
      (map LParam (ctxLps ctx)) (ctxParams ctx) (ctxNames ctx) holes cs st ;;
    qs <- nestRoot ops env ctx holes css (snd q) ;; ret (fst q::fst qs,snd qs) end.
Definition nestSeedOf ctx holes i us ds (np : nat) :=
  (mkNestKey i us (map (fun x => replaceFVars (nestKeyMap (ctxParams ctx) holes)
    (replaceApps (nestCanonSub (ctxNames ctx) (map LParam (ctxLps ctx)) (ctxNumParams ctx)) 0 (ctxNumParams ctx) x)) ds),np).
Fixpoint nestSeeds ops env ctx seeds st : Result NestState :=
  match seeds with [] => ret st | (key,np)::ks =>
    let fuel := fold_left (fun a d => Nat.max a (whnfWalkFuel d)) (keyArgs key) fuelSlack in
    q <- nestInstType ctx (hiAt ctx 0) key ;;
    r <- nestContKey ctx ops env (nestPos ops env ctx fuel) [] 0 (keyName key) (keyLevels key) (keyArgs key) np (snd q) st ;;
    nestSeeds ops env ctx ks (snd r) end.
Definition nestedBlockPositivity ops env ctx css : Result NestedPositivity :=
  holes <- unwrap Internal MissingHole (nestHoles ctx) ;;
  nestUniform ctx css ;;
  q <- nestRoot ops env ctx holes css emptyState ;;
  ret (mkNestedPositivity (stateKeys (snd q)) (map (map fst) (fst q))
    (map (map snd) (fst q)) (stateCtorNfs (snd q))).
Definition blockNestCtx p cvs find : Result (NestCtx * list Expr) :=
  cv0 <- unwrap Internal NoFormer (hd_error cvs) ;;
  pq <- unwrap Internal FormerTelescope (openPisAtFvars (B.bs_nP p) (cv_type cv0) 0) ;;
  let ctx := mkNestCtx (B.memberNames p) (B.blockLps p) (B.bs_nP p) (B.nIdxs p) (fst pq) (B.bs_resSort p) find in
  holes <- unwrap Internal MissingHole (nestHoles ctx) ;; ret (ctx,holes).
Fixpoint checkAbsCtorSorts ops env ctx (cs : list (ConstantVal * nat)) (os : list (list NestFieldKind * Expr)) : Result unit :=
  match cs,os with c::cs,o::os =>
    guard (allLevelParamsDefined (ctxLps ctx) (snd o)) Internal UndeclaredLevel ;;
    xq <- unwrap Internal CtorTelescope (openPisAtFvars (snd c) (snd o) (hiAt ctx 0)) ;;
    checkStructFieldSortsI ops env (B.levelIsProp (ctxSort ctx)) false (ctxSort ctx) (hiAt ctx 0) (fst xq) [] (snd c) ;;
    checkAbsCtorSorts ops env ctx cs os
  | _,_ => ret tt end.
Fixpoint checkAbsCtorSortsAll ops env ctx css oss : Result unit :=
  match css,oss with cs::css,os::oss => checkAbsCtorSorts ops env ctx cs os ;; checkAbsCtorSortsAll ops env ctx css oss
  | _,_ => ret tt end.
Definition checkBlockPositivity ops env find p cvs css : Result (list (list (list NestFieldKind)) * (list (list Expr) * NestState)) :=
  q <- blockNestCtx p cvs find ;;
  let '(ctx,holes) := q in
  nestUniform ctx css ;;
  r <- nestRoot ops env ctx holes css emptyState ;;
  checkAbsCtorSortsAll ops env ctx css (fst r) ;;
  ret (map (map fst) (fst r),(map (map snd) (fst r),snd r)).
Definition blockNestedBit p kinds := negb (nestKindsFlat kinds) || existsb (fun rc => negb (B.rs_tgt rc <? B.blockK p)) (B.bs_recs p).

Lemma nestUniform_inv : forall ctx css,
  nestUniform ctx css = ret tt -> forall cs c, In cs css -> In c cs -> nestUniformOk ctx (fst c) = true.
Proof.
  intros ctx css h cs c hcs hc. apply guard_ok in h as [h _].
  apply forallb_forall with (x:=cs) in h; [|exact hcs].
  apply forallb_forall with (x:=c) in h; auto.
Qed.
Theorem nestCtors_typed : forall ctx ops env rec prog hi us ds names holes cs st os st',
  nestCtors ctx ops env rec prog hi us ds names holes cs st = ret (os,st') ->
  length os = length cs /\ forall j ca, nth_error cs j = Some ca ->
    exists crest ty u,
      nestCrest names us ds holes (instantiateLevels (cv_lparams (fst ca)) us (cv_type (fst ca))) = Some crest /\
      opInfer ops env hi crest = ret ty /\ opEnsureSort ops env hi ty = ret u.
Proof.
  intros ctx ops env rec prog hi us ds names holes cs; induction cs as [|[cv nf] cs IH]; intros st os st' h.
  - cbn [nestCtors] in h. inversion h; subst. split; [reflexivity|intros [|j] ca hc; discriminate].
  - cbn [nestCtors] in h.
    apply bind_ok in h as [[] [hnd h]].
    apply bind_ok in h as [crest [hc h]].
    apply bind_ok in h as [ty [ht h]].
    apply bind_ok in h as [u [hu h]].
    apply bind_ok in h as [[ks [nds [cur st0]]] [hf h]].
    apply bind_ok in h as [[] [hd h]].
    apply bind_ok in h as [[] [hr h]].
    apply bind_ok in h as [[outs st1] [hcs h]].
    inversion h; subst os st'.
    destruct (IH _ _ _ hcs) as [hl hi']. split; [simpl; congruence|].
    intros [|j] ca hca; simpl in hca.
    + inversion hca; subst ca. exists crest,ty,u. apply unwrap_ok in hc; auto.
    + exact (hi' j ca hca).
Qed.
Theorem nestRoot_inv : forall ops env ctx holes css st outs st',
  nestRoot ops env ctx holes css st = ret (outs,st') ->
  length outs = length css /\ forall i cs, nth_error css i = Some cs ->
    exists st0 os st1,
      nestCtors ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) []
        (hiAt ctx 0) (map LParam (ctxLps ctx)) (ctxParams ctx) (ctxNames ctx) holes cs st0 = ret (os,st1) /\
      nth_error outs i = Some os.
Proof.
  intros ops env ctx holes css; induction css as [|cs css IH]; intros st outs st' h; simpl in h.
  - inversion h; subst; split; [reflexivity|intros [|i] cs hc; discriminate].
  - apply bind_ok in h as [[os st1] [hc h]].
    apply bind_ok in h as [[oss st2] [hs h]]. inversion h; subst outs st'.
    destruct (IH _ _ _ hs) as [hl hi]. split; [simpl; congruence|].
    intros [|i] cs' he; simpl in he.
    + inversion he; subst. exists st,os,st1; auto.
    + exact (hi i cs' he).
Qed.
End BlockPositivity.
Print Assumptions BlockPositivity.nestCtors_typed.
Print Assumptions BlockPositivity.nestRoot_inv.

