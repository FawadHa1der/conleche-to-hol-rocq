(** Indexed generated-recursion stage over CheckCM. Its rule overlay is
    read with a separate operation record and explicit environment flushes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceIndex SourceIndexOverlay CachedState CachedDeclarationChecks CachedGuards CachedBlockOps CachedBlockInstall.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockRecCheck.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CachedState CachedBlockOps CachedBlockInstall.
Module B:=InductiveBlocks.
Local Open Scope cached_block_scope.
Definition targetRecPins p block:=CachedDeclarationChecks.lift(GeneratedRecursorCheck.targetRecPins p block).
Definition classMinorSlot rd c ctor:=CachedDeclarationChecks.lift(GeneratedRecursorCheck.classMinorSlot rd c ctor).
Definition classFieldsOf p ihs i fs:=CachedDeclarationChecks.lift(GeneratedRecursorCheck.classFieldsOf p ihs i fs).
Definition classKeyOf np params k:=CachedDeclarationChecks.lift(GeneratedRecursorCheck.classKeyOf np params k).
Fixpoint resultMapM {A D} (f : A -> CheckCM D) xs : CheckCM (list D) :=
  match xs with [] => ret [] | x::xs => y <- f x ;; ys <- resultMapM f xs ;; ret (y::ys) end.
Fixpoint targetParamsDefEq ops env d absM pfvs xs ys : CheckCM bool :=
  match xs,ys with [],[] => ret true | a::xs,b::ys =>
    if (bvarBound a =? 0) && (bvarBound b =? 0) && (fvarRange a <=? length pfvs) && (fvarRange b <=? length pfvs) then
      let a' := absM (targetCanonParams pfvs a) in let b' := absM (targetCanonParams pfvs b) in
      if exprEq a' b' then targetParamsDefEq ops env d absM pfvs xs ys
      else opInfer ops env d a' ;; opInfer ops env d b' ;;
        ok <- opDefEq ops env d a' b' ;;
        if ok then targetParamsDefEq ops env d absM pfvs xs ys else ret false
    else ret false | _,_ => ret false end.
Definition targetClassMatch ops env p formerTys pfvs us ds lvls eds : CheckCM bool :=
  match UniverseCompare.isEquivList us lvls with Some true =>
    targetParamsDefEq ops env (length pfvs+length formerTys)
      (targetAbs (B.memberNames p) (map LParam (B.blockLps p)) (targetHoles formerTys (length pfvs))) pfvs ds eds
  | _ => ret false end.
Fixpoint targetMajorNfs ops env p formerTys pfvs us ds (ctors : list (ConstantVal*nat)) es : CheckCM (list NestCtorNf) :=
  match es with [] => ret [] | e::es =>
    rest <- targetMajorNfs ops env p formerTys pfvs us ds ctors es ;;
    if existsb (fun c => Name_eqb (cv_name (fst c)) (nfCtor e)) ctors then
      ok <- targetClassMatch ops env p formerTys pfvs us ds (nfLevels e) (nfArgs e) ;;
      ret (if ok then e::rest else rest)
    else ret rest end.
Definition targetCtorsOf env i := nestContainer (mkNestCtx [] [] 0 [] [] LZero (SourceIndex.find env)) i.
Definition targetOutsideInst env i us ds : CheckCM (nat*Level) :=
  match SourceIndex.find env i with Some (CIInd cv _) =>
    ty <- unwrap Invalid ContainerParameters (instPisWith ds (instantiateLevels (cv_lparams cv) us (cv_type cv))) ;;
    match B.piBinders ty with (bs,ESort s) => ret (length bs,s) | _ => fail Invalid ContainerSort end
  | _ => fail Invalid MissingContainer end.
Definition targetMajorOf env p ctors pfvs fvs mty : CheckCM TargetMajor :=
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
Fixpoint targetPinTys ops env d xs : CheckCM unit := match xs with [] => ret tt | x::xs =>
  opInfer ops env d x ;; targetPinTys ops env d xs end.
Definition targetMajorPins ops env rp m : CheckCM unit :=
  match majorMember m with Some _ => ret tt | None =>
    targetPinTys ops env rp (majorArgs m) ;;
    opInfer ops env rp (mkAppN (EConst (majorInd m) (majorLevels m)) (majorArgs m)) ;; ret tt end.
Definition targetK53 ops env p formerTys mc tele majDom f : CheckCM bool :=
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
Fixpoint classNodesAgree ops env p formerTys mc tele leaf fvs i es : CheckCM unit :=
  match es with [] => ret tt | e::es =>
    f <- unwrap Invalid CtorTelescope (nth_error (match targetPiDomsWith fvs (nfType e) with Some xs => xs | None => [] end) i) ;;
    ok <- targetK53 ops env p formerTys mc tele leaf f ;;
    guard ok Invalid NonValidOccurrence ;; classNodesAgree ops env p formerTys mc tele leaf fvs i es end.
Fixpoint classFieldsAgree ops env p formerTys ms fvs es i ks : CheckCM unit :=
  match ks with [] => ret tt | FieldOrdinary::ks => classFieldsAgree ops env p formerTys ms fvs es (S i) ks
  | FieldRecursive t tele::ks =>
    q <- unwrap Internal CtorTelescope (B.stripPis tele (fvarTypeD (nth i fvs defaultExpr))) ;;
    guard (classLeafAt (nth t ms defaultMajor) (snd q)) Invalid NonValidOccurrence ;;
    classNodesAgree ops env p formerTys (nth t ms defaultMajor) (fst q) (snd q) fvs i es ;;
    classFieldsAgree ops env p formerTys ms fvs es (S i) ks end.
Definition classCtorOf ops env p formerTys rd ms c ca : CheckCM ClassCtor :=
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
Fixpoint classesCtors ops env p formerTys rd ms c targets : CheckCM (list (list ClassCtor)) :=
  match targets with [] => ret [] | m::rest =>
    xs <- classCtorsOf ops env p formerTys rd ms c (majorCtors m) ;;
    xss <- classesCtors ops env p formerTys rd ms (S c) rest ;; ret (xs::xss) end.
Fixpoint classMajors ops env p ctors pfvs keys : CheckCM (list TargetMajor) :=
  match keys with [] => ret [] | key::keys =>
    m <- targetMajorOf env p ctors pfvs pfvs (mkAppN (EConst (classInd key) (classLevels key)) (classArgs key)) ;;
    targetMajorPins ops env (B.bs_nP p) m ;;
    ms <- classMajors ops env p ctors pfvs keys ;; ret (m::ms) end.
Fixpoint classesNfs ops env p formerTys tbl ms : CheckCM (list TargetMajor) :=
  match ms with [] => ret [] | m::ms =>
    es <- targetMajorNfs ops env p formerTys (majorOpeners m) (majorLevels m) (majorArgs m) (majorCtors m) tbl ;;
    rest <- classesNfs ops env p formerTys tbl ms ;; ret (majorWithNfs m es::rest) end.
Definition classFormerTy env cvs m : CheckCM Expr :=
  match majorMember m with Some t => ret (cv_type (nth t cvs B.defaultCV))
  | None => match SourceIndex.find env (majorInd m) with Some (CIInd cv _) => ret (instantiateLevels (cv_lparams cv) (majorLevels m) (cv_type cv))
    | _ => fail Internal MissingContainer end end.
Definition classConstOk ops env cv : CheckCM unit :=
  guard (negb (isSome (SourceIndex.find env (cv_name cv)))) Invalid DuplicateName ;;
  guard (negb (Name_mem (cv_name cv) reservedBasisNames)) Invalid ReservedName ;;
  guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels ;;
  guard (looseBVarsBounded 0 (cv_type cv)) Internal LooseVariable ;;
  guard (negb (hasFvar (cv_type cv))) Internal FreeVariable ;;
  guard (allLevelParamsDefined (cv_lparams cv) (cv_type cv)) Invalid UndeclaredLevel ;;
  guard (CachedGuards.constsResolveFP env (cv_type cv)) (if B.mentionsAnyConst [sorryAxName] (cv_type cv) then Unsupported else Invalid) UnresolvedConstant ;;
  ty <- opInfer ops env 0 (cv_type cv) ;; opEnsureSort ops env 0 ty ;; ret tt.
Definition classRecTyOk ops env g k rc cvi c : CheckCM ConstantVal :=
  let ci := nth c (genClasses g) defaultMajor in
  guard (B.rs_tgt rc =? match majorMember ci with Some t => t | None => k end) Invalid NonValidOccurrence ;;
  guard ((B.rs_rP rc =? genNumParams g+length (genSlots g)) && (B.rs_mI rc =? B.rs_rP rc+majorNumIndices ci)) Invalid ParameterMismatch ;;
  ty <- unwrap Internal FormerTelescope (classGenRecTy g c) ;;
  let cvg := mkConstantVal (cv_name (B.rs_cvR rc)) (cv_lparams (B.rs_cvR rc)) ty in
  classConstOk ops env cvg ;;
  ok <- opDefEq ops env 0 (cv_type cvi) (cv_type cvg) ;;
  guard ok Invalid FormerSort ;; ret cvg.
Fixpoint classRecTysOk ops env g k rcs cvs cs : CheckCM (list ConstantVal) :=
  match rcs,cvs,cs with [],_,_ => ret [] | rc::rcs,cv::cvs,c::cs =>
    x <- classRecTyOk ops env g k rc cv c ;; xs <- classRecTysOk ops env g k rcs cvs cs ;; ret (x::xs)
  | _,_,_ => fail Internal FormerTelescope end.
Definition classRuleOk ops envT envR cv n gen : CheckCM Expr :=
  guard (looseBVarsBounded 0 gen && negb (hasFvar gen)) Internal LooseVariable ;;
  guard (allLevelParamsDefined (cv_lparams cv) gen) Internal UndeclaredLevel ;;
  guard (CachedGuards.constsResolveFP envR gen) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant ;;
  opInfer ops envR 0 gen ;;
  q <- unwrap Internal CtorTelescope (stripLams n gen) ;;
  guard (forallb (CachedGuards.constsResolveFP envT) (fst q)) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant ;;
  ret gen.
Fixpoint classRulesOk ops envT envR g recOf cv c xs : CheckCM (list Expr) :=
  match xs with [] => ret [] | x::xs =>
    gen <- unwrap Invalid MissingContainer (classGenRule g recOf (map LParam (cv_lparams cv)) c x) ;;
    r <- classRuleOk ops envT envR cv (genNumParams g+length (genSlots g)+ctorNumFields x) gen ;;
    rs <- classRulesOk ops envT envR g recOf cv c xs ;; ret (r::rs) end.
Fixpoint classRecsRulesOk ops envT envR g recOf cvs cs : CheckCM (list (ConstantVal*(TargetMajor*list Expr))) :=
  match cvs,cs with cv::cvs,c::cs =>
    rhss <- classRulesOk ops envT envR g recOf cv c (nth c (genCtors g) []) ;;
    xs <- classRecsRulesOk ops envT envR g recOf cvs cs ;;
    ret ((cv,(nth c (genClasses g) defaultMajor,rhss))::xs)
  | _,_ => ret [] end.
Fixpoint classStreamRecs ops env rcs : CheckCM (list ConstantVal) :=
  match rcs with [] => ret [] | rc::rcs => checkConstantVal ops env (B.rs_cvR rc) ;;
    cvs <- classStreamRecs ops env rcs ;; ret (B.rs_cvR rc::cvs) end.
Definition classNPcOf p env i := if Name_mem i (B.memberNames p) then B.bs_nP p
  else match SourceIndex.find env i with Some (CIInd _ caps) => caps_nparams caps | _ => 0 end.
Definition checkBlockClasses ops env p params ctors : CheckCM (ClassRead*list TargetMajor) :=
  rd <- unwrap Invalid FormerTelescope (classRead (B.bs_nP p) (classNPcOf p env) (B.bs_recs p)) ;;
  keys <- resultMapM (classKeyOf (B.bs_nP p) params) (classes rd) ;;
  ms <- classMajors ops env p ctors params keys ;;
  guard (forallb (fun t => length (filter (fun m => B.optionNatEq (majorMember m) (Some t)) ms) =? 1) (seq 0 (B.blockK p))) Invalid NonValidOccurrence ;;
  ret (rd,ms).
Fixpoint blockRecInfosBare p i(rs:list(ConstantVal*nat)):=match rs with
  |[]=>[]|(cv,_)::rest=>CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)[]::blockRecInfosBare p(S i)rest end.
Definition classFeROvl p ms cvs recCls fe:=SourceIndex.overlay fe(rev(blockRecInfosBare p 0
  (map(fun q=>(fst q,majorNumIndices(nth(snd q)ms defaultMajor)))(combine cvs recCls)))).
Record ShadowOps:=mkShadowOps{
  opsAt:SourceIndex.Indexed->Ops;
  opsRuleR:SourceIndex.Indexed->Ops;
  flush:CheckCM unit;
  ruleEnv:B.BlockShape->list TargetMajor->list ConstantVal->list nat->SourceIndex.Indexed->SourceIndex.Indexed
}.
Definition shadow mode fuel:=mkShadowOps(CachedBlockOps.shared mode fuel)(CachedBlockOps.rule mode fuel)flushC classFeROvl.
Definition genRecCheck so env p nested params tbl rd ms cvs block : CheckCM (list (ConstantVal*(TargetMajor*list Expr))) :=
  targetRecPins p block ;;
  let ops:=opsAt so env in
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
  let envR := ruleEnv so p ms gens (readClasses rd) env in
  flush so ;;
  out <- classRecsRulesOk (opsRuleR so envR) env envR g (classRecOf (readClasses rd) gens) gens (readClasses rd) ;;
  flush so ;;ret out.

Theorem bare_records:forall p rs i env,
  B.consBlockRecsBare p i rs env=mkEnv(rev(blockRecInfosBare p i rs)++env_consts env)(env_tables env).
Proof.
  intros p rs;induction rs as[|[cv ni]rs ih];intros i env;[destruct env;reflexivity|].
  cbn[B.consBlockRecsBare blockRecInfosBare];rewrite ih;cbn[rev env_consts env_tables].
  rewrite <-app_assoc;reflexivity.
Qed.
Theorem overlay_environment:forall p ms cvs cls fe,
  SourceIndex.environment(classFeROvl p ms cvs cls fe)=
  GeneratedRecursorCheck.classFeR p ms cvs cls(SourceIndex.environment fe).
Proof. intros;unfold classFeROvl,GeneratedRecursorCheck.classFeR;rewrite bare_records;reflexivity. Qed.
Theorem overlay_lookup:forall p ms cvs cls env n,
  SourceIndex.find(classFeROvl p ms cvs cls(SourceIndex.make env))n=
  Env_find(GeneratedRecursorCheck.classFeR p ms cvs cls env)n.
Proof.
  intros;unfold classFeROvl,GeneratedRecursorCheck.classFeR;rewrite bare_records.
  apply SourceIndexOverlay.find.
Qed.
End CachedBlockRecCheck.
Print Assumptions CachedBlockRecCheck.overlay_environment.
Print Assumptions CachedBlockRecCheck.overlay_lookup.
