(** Generated-recursion validation, pure environment implementation of the
    source RecCheck.lean and GenRec.lean stages. The source's FEnv/ShadowOps
    pure instance is extensionally ordinary lookup and list consing here;
    cached-operation refinement remains separate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Numbers.DecimalNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRecursorCheck.
Import BlockInstallation BlockPositivity BlockRecursors.
Module B := InductiveBlocks.
Fixpoint resultMapM {A D} (f : A -> Result D) xs : Result (list D) :=
  match xs with [] => ret [] | x::xs => y <- f x ;; ys <- resultMapM f xs ;; ret (y::ys) end.
Fixpoint targetAbs names lvls holes e :=
  match e with
  | EConst n us => if B.levelListEq us lvls then
      match B.findNameIdx names n with Some t => nth t holes e | None => e end else e
  | EApp a b => EApp (targetAbs names lvls holes a) (targetAbs names lvls holes b)
  | ELam a b => ELam (targetAbs names lvls holes a) (targetAbs names lvls holes b)
  | EForall a b => EForall (targetAbs names lvls holes a) (targetAbs names lvls holes b)
  | ELet a b c => ELet (targetAbs names lvls holes a) (targetAbs names lvls holes b) (targetAbs names lvls holes c)
  | EProj s i e => EProj s i (targetAbs names lvls holes e) | _ => e end.
Definition targetHoles tys base := map (fun t => EFVar (base+t) (nth t tys defaultExpr)) (seq 0 (length tys)).
Definition eraseFVarTys := replaceFVars (fun i => Some (EFVar i (ESort LZero))).
Definition targetCanonParams pfvs := replaceFVars (nth_error pfvs).
Fixpoint targetParamsDefEq ops env d absM pfvs xs ys : Result bool :=
  match xs,ys with [],[] => ret true | a::xs,b::ys =>
    if (bvarBound a =? 0) && (bvarBound b =? 0) && (fvarRange a <=? length pfvs) && (fvarRange b <=? length pfvs) then
      let a' := absM (targetCanonParams pfvs a) in let b' := absM (targetCanonParams pfvs b) in
      if exprEq a' b' then targetParamsDefEq ops env d absM pfvs xs ys
      else opInfer ops env d a' ;; opInfer ops env d b' ;;
        ok <- opDefEq ops env d a' b' ;;
        if ok then targetParamsDefEq ops env d absM pfvs xs ys else ret false
    else ret false | _,_ => ret false end.
Definition targetClassMatch ops env p formerTys pfvs us ds lvls eds : Result bool :=
  match UniverseCompare.isEquivList us lvls with Some true =>
    targetParamsDefEq ops env (length pfvs+length formerTys)
      (targetAbs (B.memberNames p) (map LParam (B.blockLps p)) (targetHoles formerTys (length pfvs))) pfvs ds eds
  | _ => ret false end.
Fixpoint targetMajorNfs ops env p formerTys pfvs us ds (ctors : list (ConstantVal*nat)) es : Result (list NestCtorNf) :=
  match es with [] => ret [] | e::es =>
    rest <- targetMajorNfs ops env p formerTys pfvs us ds ctors es ;;
    if existsb (fun c => Name_eqb (cv_name (fst c)) (nfCtor e)) ctors then
      ok <- targetClassMatch ops env p formerTys pfvs us ds (nfLevels e) (nfArgs e) ;;
      ret (if ok then e::rest else rest)
    else ret rest end.
Definition targetCtorsOf env i := nestContainer (mkNestCtx [] [] 0 [] [] LZero (Env_find env)) i.
Definition targetOutsideInst env i us ds : Result (nat*Level) :=
  match Env_find env i with Some (CIInd cv _) =>
    ty <- unwrap Invalid ContainerParameters (instPisWith ds (instantiateLevels (cv_lparams cv) us (cv_type cv))) ;;
    match B.piBinders ty with (bs,ESort s) => ret (length bs,s) | _ => fail Invalid ContainerSort end
  | _ => fail Invalid MissingContainer end.
Definition targetMajorOf env p ctors pfvs fvs mty : Result TargetMajor :=
  let args := getAppArgs mty in
  match getAppFn mty with EConst i us =>
    match B.findNameIdx (B.memberNames p) i with
    | Some t =>
      ms <- unwrap Internal MissingHole (nth_error (B.bs_members p) t) ;;
      cs <- unwrap Internal CtorTelescope (nth_error ctors t) ;;
      guard (B.levelListEq us (map LParam (B.blockLps p)) && exprListEq (firstn (B.bs_nP p) args) (firstn (B.bs_nP p) fvs)) Invalid ParameterMismatch ;;
      ret (mkTargetMajor i us (firstn (B.bs_nP p) fvs) (B.bs_nP p) (B.ms_nIdx ms) cs (Some t) [] pfvs)
    | None =>
      guard (negb (Name_eqb i quotName)) Invalid NonValidOccurrence ;;
      q <- unwrap Invalid MissingContainer (targetCtorsOf env i) ;;
      let ds := firstn (fst q) args in
      guard ((length ds =? fst q) && forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? B.bs_nP p)) ds) Invalid ContainerLocalVariable ;;
      guard (existsb (nestOcc (B.memberNames p) 0 0) ds) Invalid NonValidOccurrence ;;
      r <- targetOutsideInst env i us ds ;;
      ok <- liftFueled UniverseMismatch (UniverseCompare.isEquiv (snd r) (B.bs_resSort p)) ;;
      guard ok Invalid UniverseMismatch ;;
      ret (mkTargetMajor i us ds (fst q) (fst r) (snd q) None [] pfvs) end
  | _ => fail Invalid MissingContainer end.
Fixpoint targetPinTys ops env d xs : Result unit := match xs with [] => ret tt | x::xs =>
  opInfer ops env d x ;; targetPinTys ops env d xs end.
Definition targetMajorPins ops env rp m : Result unit :=
  match majorMember m with Some _ => ret tt | None =>
    targetPinTys ops env rp (majorArgs m) ;;
    opInfer ops env rp (mkAppN (EConst (majorInd m) (majorLevels m)) (majorArgs m)) ;; ret tt end.
Definition withRecs p recs := B.mkBlockShape (B.bs_members p) recs (B.bs_nP p) (B.bs_elim p) (B.bs_resSort p) (B.bs_large p) (B.bs_isProp p).
Fixpoint decimalBytes n := match n with
  | Decimal.Nil => []
  | Decimal.D0 n => 48::decimalBytes n | Decimal.D1 n => 49::decimalBytes n
  | Decimal.D2 n => 50::decimalBytes n | Decimal.D3 n => 51::decimalBytes n
  | Decimal.D4 n => 52::decimalBytes n | Decimal.D5 n => 53::decimalBytes n
  | Decimal.D6 n => 54::decimalBytes n | Decimal.D7 n => 55::decimalBytes n
  | Decimal.D8 n => 56::decimalBytes n | Decimal.D9 n => 57::decimalBytes n end.
Definition auxRecName n0 i := NStr n0 ([114;101;99;95]++decimalBytes (Nat.to_uint (S i))).
Definition targetRecPins p block : Result unit :=
  guard (B.blockRecLpsOk p) Invalid UndeclaredLevel ;;
  guard (B.blockRecNamesUnreserved p) Invalid ReservedName ;;
  let own := filter (fun rc => B.rs_tgt rc <? B.blockK p) (B.bs_recs p) in
  let aux := filter (fun rc => negb (B.rs_tgt rc <? B.blockK p)) (B.bs_recs p) in
  guard (B.blockRecNameSetOk (withRecs p own)) Invalid ParameterMismatch ;;
  let want := map (auxRecName (hd NAnon (B.memberNames p))) (seq 0 (length aux)) in
  let got := map (fun rc => cv_name (B.rs_cvR rc)) aux in
  guard ((length got =? length want) && forallb (fun n => Name_mem n got) want && forallb (fun n => Name_mem n want) got) Invalid ParameterMismatch ;;
  guard (Name_nodup (map (fun rc => cv_name (B.rs_cvR rc)) (B.bs_recs p))) Invalid DuplicateName ;;
  match B.blockSplit block with Some (cvs,(cs,rs)) =>
    guard ((length cvs =? B.blockK p) && (length rs =? length (B.bs_recs p)) &&
      list_Name_eqb (map (fun c => cv_name (fst c)) (B.allCtors p)) (map (fun c => cv_name (fst c)) cs)) Invalid CtorReturn
  | None => fail Invalid CtorTelescope end.
Definition targetCtorAt m c := match majorMember m with Some _ => cv_type c | None => instantiateLevels (cv_lparams c) (majorLevels m) (cv_type c) end.
Definition targetK53 ops env p formerTys mc tele majDom f : Result bool :=
  match B.stripPis (length tele) f with None => ret false | Some (teleW,leafW) =>
    if negb (exprListEq (map eraseFVarTys teleW) (map eraseFVarTys tele)) then ret false
    else match getAppFn leafW,getAppFn majDom with EConst i' us',EConst i _ =>
      if Name_eqb i' i && (length (getAppArgs leafW) =? length (getAppArgs majDom)) &&
        exprListEq (map eraseFVarTys (skipn (majorNumParams mc) (getAppArgs leafW)))
          (map eraseFVarTys (skipn (majorNumParams mc) (getAppArgs majDom))) &&
        nestOcc (B.memberNames p) 0 0 (mkAppN (EConst i' us') (firstn (majorNumParams mc) (getAppArgs leafW))) then
        targetClassMatch ops env p formerTys (majorOpeners mc) (majorLevels mc) (majorArgs mc) us'
          (firstn (majorNumParams mc) (getAppArgs leafW))
      else ret false | _,_ => ret false end end.
Definition classMinorSlot rd c ctor : Result (nat * list (nat*nat)) :=
  match filterMap (fun s => match nth_error (readSlots rd) s with Some (Minor c' ctor' ihs) =>
    if (c' =? c) && Name_eqb ctor' ctor then Some (s,ihs) else None | _ => None end) (seq 0 (length (readSlots rd))) with
  | [x] => ret x | _ => fail Invalid ParameterMismatch end.
Fixpoint classFieldsOf p ihs i fs : Result (list ClassField) :=
  match fs with [] => ret [] | f::fs =>
    let w := fvarTypeD f in
    k <- (match nestOcc (B.memberNames p) 0 0 w,filter (fun q => fst q =? i) ihs with
      | false,[] => ret FieldOrdinary
      | true,[(_,t)] => ret (FieldRecursive t (length (fst (B.piBinders w))))
      | _,_ => fail Invalid NonValidOccurrence end) ;;
    ks <- classFieldsOf p ihs (S i) fs ;; ret (k::ks) end.
Fixpoint classNodesAgree ops env p formerTys mc tele leaf fvs i es : Result unit :=
  match es with [] => ret tt | e::es =>
    f <- unwrap Invalid CtorTelescope (nth_error (match targetPiDomsWith fvs (nfType e) with Some xs => xs | None => [] end) i) ;;
    ok <- targetK53 ops env p formerTys mc tele leaf f ;;
    guard ok Invalid NonValidOccurrence ;; classNodesAgree ops env p formerTys mc tele leaf fvs i es end.
Definition classLeafAt m leaf := match getAppFn leaf with EConst i _ => Name_eqb i (majorInd m) | _ => false end.
Fixpoint classFieldsAgree ops env p formerTys ms fvs es i ks : Result unit :=
  match ks with [] => ret tt | FieldOrdinary::ks => classFieldsAgree ops env p formerTys ms fvs es (S i) ks
  | FieldRecursive t tele::ks =>
    q <- unwrap Internal CtorTelescope (B.stripPis tele (fvarTypeD (nth i fvs defaultExpr))) ;;
    guard (classLeafAt (nth t ms defaultMajor) (snd q)) Invalid NonValidOccurrence ;;
    classNodesAgree ops env p formerTys (nth t ms defaultMajor) (fst q) (snd q) fvs i es ;;
    classFieldsAgree ops env p formerTys ms fvs es (S i) ks end.
Definition classCtorOf ops env p formerTys rd ms c ca : Result ClassCtor :=
  let es := filter (fun e => Name_eqb (nfCtor e) (cv_name (fst ca))) (majorNfs (nth c ms defaultMajor)) in
  e0 <- unwrap Internal CtorTelescope (hd_error es) ;;
  q <- classMinorSlot rd c (cv_name (fst ca)) ;;
  oq <- unwrap Internal CtorTelescope (openPisAtFvars (snd ca) (nfType e0) (B.bs_nP p+B.blockK p)) ;;
  ks <- classFieldsOf p (snd q) 0 (fst oq) ;;
  classFieldsAgree ops env p formerTys ms (fst oq) es 0 ks ;;
  let m := nth c ms defaultMajor in
  tyd <- unwrap Internal ContainerParameters (instPisWith (majorArgs m) (targetCtorAt m (fst ca))) ;;
  ret (mkClassCtor (fst ca) (snd ca) ks tyd (nfType e0)).
Definition classCtorsOf ops env p formerTys rd ms c := resultMapM (classCtorOf ops env p formerTys rd ms c).
Fixpoint classesCtors ops env p formerTys rd ms c targets : Result (list (list ClassCtor)) :=
  match targets with [] => ret [] | m::rest =>
    xs <- classCtorsOf ops env p formerTys rd ms c (majorCtors m) ;;
    xss <- classesCtors ops env p formerTys rd ms (S c) rest ;; ret (xs::xss) end.
Fixpoint classMajors ops env p ctors pfvs keys : Result (list TargetMajor) :=
  match keys with [] => ret [] | key::keys =>
    m <- targetMajorOf env p ctors pfvs pfvs (mkAppN (EConst (classInd key) (classLevels key)) (classArgs key)) ;;
    targetMajorPins ops env (B.bs_nP p) m ;;
    ms <- classMajors ops env p ctors pfvs keys ;; ret (m::ms) end.
Definition majorWithNfs m es := mkTargetMajor (majorInd m) (majorLevels m) (majorArgs m)
  (majorNumParams m) (majorNumIndices m) (majorCtors m) (majorMember m) es (majorOpeners m).
Fixpoint classesNfs ops env p formerTys tbl ms : Result (list TargetMajor) :=
  match ms with [] => ret [] | m::ms =>
    es <- targetMajorNfs ops env p formerTys (majorOpeners m) (majorLevels m) (majorArgs m) (majorCtors m) tbl ;;
    rest <- classesNfs ops env p formerTys tbl ms ;; ret (majorWithNfs m es::rest) end.
Definition classFormerTy env cvs m : Result Expr :=
  match majorMember m with Some t => ret (cv_type (nth t cvs B.defaultCV))
  | None => match Env_find env (majorInd m) with Some (CIInd cv _) => ret (instantiateLevels (cv_lparams cv) (majorLevels m) (cv_type cv))
    | _ => fail Internal MissingContainer end end.
Definition classConstOk ops env cv : Result unit :=
  guard (negb (isSome (Env_find env (cv_name cv)))) Invalid DuplicateName ;;
  guard (negb (Name_mem (cv_name cv) reservedBasisNames)) Invalid ReservedName ;;
  guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels ;;
  guard (looseBVarsBounded 0 (cv_type cv)) Internal LooseVariable ;;
  guard (negb (hasFvar (cv_type cv))) Internal FreeVariable ;;
  guard (allLevelParamsDefined (cv_lparams cv) (cv_type cv)) Invalid UndeclaredLevel ;;
  guard (constsResolve env (cv_type cv)) (if B.mentionsAnyConst [sorryAxName] (cv_type cv) then Unsupported else Invalid) UnresolvedConstant ;;
  ty <- opInfer ops env 0 (cv_type cv) ;; opEnsureSort ops env 0 ty ;; ret tt.
Definition classRecTyOk ops env g k rc cvi c : Result ConstantVal :=
  let ci := nth c (genClasses g) defaultMajor in
  guard (B.rs_tgt rc =? match majorMember ci with Some t => t | None => k end) Invalid NonValidOccurrence ;;
  guard ((B.rs_rP rc =? genNumParams g+length (genSlots g)) && (B.rs_mI rc =? B.rs_rP rc+majorNumIndices ci)) Invalid ParameterMismatch ;;
  ty <- unwrap Internal FormerTelescope (classGenRecTy g c) ;;
  let cvg := mkConstantVal (cv_name (B.rs_cvR rc)) (cv_lparams (B.rs_cvR rc)) ty in
  classConstOk ops env cvg ;;
  ok <- opDefEq ops env 0 (cv_type cvi) (cv_type cvg) ;;
  guard ok Invalid FormerSort ;; ret cvg.
Fixpoint classRecTysOk ops env g k rcs cvs cs : Result (list ConstantVal) :=
  match rcs,cvs,cs with [],_,_ => ret [] | rc::rcs,cv::cvs,c::cs =>
    x <- classRecTyOk ops env g k rc cv c ;; xs <- classRecTysOk ops env g k rcs cvs cs ;; ret (x::xs)
  | _,_,_ => fail Internal FormerTelescope end.
Fixpoint stripLams n e : option (list Expr*Expr) :=
  match n,e with 0,_ => Some ([],e) | S n,ELam dom b => option_map (fun q => (dom::fst q,snd q)) (stripLams n b) | _,_ => None end.
Definition classRuleOk ops envT envR cv n gen : Result Expr :=
  guard (looseBVarsBounded 0 gen && negb (hasFvar gen)) Internal LooseVariable ;;
  guard (allLevelParamsDefined (cv_lparams cv) gen) Internal UndeclaredLevel ;;
  guard (constsResolve envR gen) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant ;;
  opInfer ops envR 0 gen ;;
  q <- unwrap Internal CtorTelescope (stripLams n gen) ;;
  guard (forallb (constsResolve envT) (fst q)) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant ;;
  ret gen.
Fixpoint classRulesOk ops envT envR g recOf cv c xs : Result (list Expr) :=
  match xs with [] => ret [] | x::xs =>
    gen <- unwrap Invalid MissingContainer (classGenRule g recOf (map LParam (cv_lparams cv)) c x) ;;
    r <- classRuleOk ops envT envR cv (genNumParams g+length (genSlots g)+ctorNumFields x) gen ;;
    rs <- classRulesOk ops envT envR g recOf cv c xs ;; ret (r::rs) end.
Fixpoint classRecsRulesOk ops envT envR g recOf cvs cs : Result (list (ConstantVal*(TargetMajor*list Expr))) :=
  match cvs,cs with cv::cvs,c::cs =>
    rhss <- classRulesOk ops envT envR g recOf cv c (nth c (genCtors g) []) ;;
    xs <- classRecsRulesOk ops envT envR g recOf cvs cs ;;
    ret ((cv,(nth c (genClasses g) defaultMajor,rhss))::xs)
  | _,_ => ret [] end.
Fixpoint classStreamRecs ops env rcs : Result (list ConstantVal) :=
  match rcs with [] => ret [] | rc::rcs => checkConstantVal ops env (B.rs_cvR rc) ;;
    cvs <- classStreamRecs ops env rcs ;; ret (B.rs_cvR rc::cvs) end.
Definition classKeyCanon params k := mkClassKey (classInd k) (classLevels k) (map (targetCanonParams params) (classArgs k)).
Definition classNPcOf p env i := if Name_mem i (B.memberNames p) then B.bs_nP p
  else match Env_find env i with Some (CIInd _ caps) => caps_nparams caps | _ => 0 end.
Definition classSeeds ctx holes ms := filterMap (fun m => match majorMember m with Some _ => None
  | None => Some (nestSeedOf ctx holes (majorInd m) (majorLevels m) (majorArgs m) (majorNumParams m)) end) ms.
Definition classKeyOf np params k : Result ClassKey :=
  let k := classKeyCanon params k in
  guard (forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? np)) (classArgs k)) Invalid ContainerLocalVariable ;; ret k.
Definition checkBlockClasses ops env p params ctors : Result (ClassRead*list TargetMajor) :=
  rd <- unwrap Invalid FormerTelescope (classRead (B.bs_nP p) (classNPcOf p env) (B.bs_recs p)) ;;
  keys <- resultMapM (classKeyOf (B.bs_nP p) params) (classes rd) ;;
  ms <- classMajors ops env p ctors params keys ;;
  guard (forallb (fun t => length (filter (fun m => B.optionNatEq (majorMember m) (Some t)) ms) =? 1) (seq 0 (B.blockK p))) Invalid NonValidOccurrence ;;
  ret (rd,ms).
Definition classRecOf recCls cvs t := option_map (fun r => cv_name (nth r cvs B.defaultCV))
  (find (fun r => nth r recCls 0 =? t) (seq 0 (length cvs))).
Definition classFeR p ms cvs recCls env := B.consBlockRecsBare p 0
  (map (fun q => (fst q,majorNumIndices (nth (snd q) ms defaultMajor))) (combine cvs recCls)) env.
Definition genWithPrefix g pre := mkClassGen (genNumParams g) (genParams g) (genClasses g)
  (genFormerTys g) (genSlots g) (genCtors g) (genElim g) pre.
Definition genRecCheck ops env p nested params tbl rd ms cvs block : Result (list (ConstantVal*(TargetMajor*list Expr))) :=
  targetRecPins p block ;;
  stream <- classStreamRecs ops env (B.bs_recs p) ;;
  guard (0 <? B.blockK p) Invalid NoFormer ;;
  guard (negb (B.bs_large p && negb (blockLargeElimAllowed p (nested || existsb (fun m => negb (isSome (majorMember m))) ms)))) Invalid LargePropElimination ;;
  let formerTys := map cv_type cvs in
  ms <- classesNfs ops env p formerTys tbl ms ;;
  ctors <- classesCtors ops env p formerTys rd ms 0 ms ;;
  guard (length (filter isMinor (readSlots rd)) =? fold_right Nat.add 0 (map (@length ClassCtor) ctors)) Invalid ParameterMismatch ;;
  tys <- resultMapM (classFormerTy env cvs) ms ;;
  let g0 := mkClassGen (B.bs_nP p) params ms tys (readSlots rd) ctors (structElimLevel (B.bs_elim p) (B.bs_large p)) [] in
  pre <- unwrap Internal FormerTelescope (prefixBinders g0) ;;
  let g := genWithPrefix g0 pre in
  gens <- classRecTysOk ops env g (B.blockK p) (B.bs_recs p) stream (readClasses rd) ;;
  let envR := classFeR p ms gens (readClasses rd) env in
  classRecsRulesOk ops env envR g (classRecOf (readClasses rd) gens) gens (readClasses rd).
End GeneratedRecursorCheck.
