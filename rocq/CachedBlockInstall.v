(** Stateful, indexed former and constructor stages of BlockInstallF.
    The operation order matches the pure shared installer, while all core
    calls thread one CheckCM state and all guards use FEnv lookup. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall SourceIndex CachedState
  CachedGuards CachedIndexedValues CachedBlockOps.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockInstall.
Import BlockInstallation CachedState CachedBlockOps.
Module B:=InductiveBlocks.
Local Open Scope cached_block_scope.
Fixpoint consBlockInds p isRec cvs i fe:=match cvs with
  |[]=>fe|cv::rest=>consBlockInds p isRec rest(S i)(SourceIndex.push fe(CIInd cv(B.blockCapsAt p i isRec)))end.
Fixpoint consSumCtors np ctors fe:=match ctors with
  |[]=>fe|(cv,nf)::rest=>consSumCtors np rest(SourceIndex.push fe(CICtor cv np nf))end.
Fixpoint consBlockCtors np ctors fe:=match ctors with
  |[]=>fe|cs::rest=>consBlockCtors np rest(consSumCtors np cs fe)end.
Definition checkConstantVal ops env cv : CheckCM unit :=
  guard (negb (isSome (SourceIndex.find env (cv_name cv)))) Invalid DuplicateName ;;
  guard (negb (Name_mem (cv_name cv) reservedBasisNames)) Invalid ReservedName ;;
  guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels ;;
  guard (looseBVarsBounded 0 (cv_type cv)) Invalid LooseVariable ;;
  guard (negb (hasFvar (cv_type cv))) Invalid FreeVariable ;;
  guard (allLevelParamsDefined (cv_lparams cv) (cv_type cv)) Invalid UndeclaredLevel ;;
  guard (CachedGuards.constsResolveFP env (cv_type cv))
    (CachedIndexedValues.unresolved env (cv_type cv)) UnresolvedConstant ;;
  st <- opInfer ops env 0 (cv_type cv) ;;
  opEnsureSort ops env 0 st ;; ret tt.
Fixpoint whnfTelescope ops env i n e : CheckCM (list Expr * Level) :=
  match n with
  | 0 => e' <- opWhnf ops env i e ;;
      match e' with ESort s => ret ([],s) | _ => fail Invalid FormerSort end
  | S n => e' <- opWhnf ops env i e ;;
      match e' with EForall dom body =>
        q <- whnfTelescope ops env (S i) n (instantiate1 body (EFVar i dom) 0) ;; ret (dom::fst q,snd q)
      | _ => fail Invalid FormerTelescope end end.
Definition checkSumTele ops env cv n cv0 : CheckCM (ConstantVal * Level) :=
  match B.stripPis n (cv_type cv0) with
  | Some (_,ESort s) => ret (cv0,s)
  | _ => q <- whnfTelescope ops env 0 n (cv_type cv0) ;;
    let cv' := mkConstantVal (cv_name cv) (cv_lparams cv) (closeTelescope (fst q) 0 (ESort (snd q))) in
    checkConstantVal ops env cv' ;; ret (cv',snd q) end.
Definition checkBlockTele ops env np ms : CheckCM (ConstantVal * Level) :=
  checkConstantVal ops env (B.ms_cvT ms) ;;
  q <- checkSumTele ops env (B.ms_cvT ms) (np+B.ms_nIdx ms) (B.ms_cvT ms) ;;
  t <- unwrap Internal FormerTelescope (B.stripPis (np+B.ms_nIdx ms) (cv_type (fst q))) ;;
  match snd t with
  | ESort s => guard (Level_eqb s (snd q)) Internal FormerSort ;; ret q
  | _ => fail Internal FormerSort end.
Fixpoint checkBlockTeles ops env np members : CheckCM (list (ConstantVal * Level)) :=
  match members with [] => ret [] | ms::rest =>
    q <- checkBlockTele ops env np ms ;; qs <- checkBlockTeles ops env np rest ;; ret (q::qs) end.
Fixpoint checkDomsAt ops env kind off fvs doms n : CheckCM unit :=
  match n with 0 => ret tt | S j =>
    a <- unwrap Internal DomainIndex (nth_error fvs j) ;;
    b <- unwrap Internal DomainIndex (nth_error doms j) ;;
    ok <- opDefEq ops env (off+j) (fvarTypeD a) b ;;
    guard ok kind ParameterMismatch ;; checkDomsAt ops env kind off fvs doms j end.
Definition checkStructDomsAt ops env := checkDomsAt ops env Unsupported.
Definition checkBlockDomsAt ops env := checkDomsAt ops env Invalid.
Fixpoint checkBlockAgree ops env np cv0 s0 cvs : CheckCM unit :=
  match cvs with [] => ret tt | (cv,s)::rest =>
    tq0 <- unwrap Internal FormerTelescope (openPisAtFvars np (cv_type cv0) 0) ;;
    tq <- unwrap Invalid ParameterMismatch (openPisAtFvars np (cv_type cv) 0) ;;
    guard (length (fst tq) =? length (fst tq0)) Invalid ParameterMismatch ;;
    checkBlockDomsAt ops env 0 (fst tq) (map fvarTypeD (fst tq0)) np ;;
    eq <- liftFueled UniverseMismatch (UniverseCompare.isEquiv s s0) ;;
    guard eq Invalid UniverseMismatch ;; checkBlockAgree ops env np cv0 s0 rest end.
Definition checkBlockInds ops env p isRec : CheckCM (SourceIndex.Indexed * (list ConstantVal * B.BlockShape)) :=
  match B.bs_members p with [] => fail Internal NoFormer | ms0::rest =>
    q <- checkBlockTele ops env (B.bs_nP p) ms0 ;;
    qs <- checkBlockTeles ops env (B.bs_nP p) rest ;;
    checkBlockAgree ops env (B.bs_nP p) (fst q) (snd q) qs ;;
    let p1 := B.withSort p (snd q) in let cvs := fst q :: map fst qs in
    ret (consBlockInds p1 isRec cvs 0 env,(cvs,p1)) end.
Fixpoint checkStructFieldSortsI ops env isProp (large : bool) s np fvs idxArgs n : CheckCM (list Level) :=
  match n with 0 => ret [] | S j =>
    fv <- unwrap Internal FieldIndex (nth_error fvs j) ;;
    ty <- opInfer ops env (np+j) (fvarTypeD fv) ;;
    u <- opEnsureSort ops env (np+j) ty ;;
    (if negb isProp then
       ok <- liftFueled FieldUniverse (UniverseCompare.leq u s) ;; guard ok Invalid FieldUniverse
     else if large then guard (B.levelIsProp u || existsb (exprEq fv) idxArgs) Invalid LargePropElimination
     else ret tt) ;;
    us <- checkStructFieldSortsI ops env isProp large s np fvs idxArgs j ;; ret (us++[u]) end.
Definition checkSumCtor ops env0 env t lps np ni resSort isProp large cv nf cvTa : CheckCM (ConstantVal * list Level) :=
  checkConstantVal ops env cv ;;
  cb <- unwrap Unsupported CtorTelescope (B.stripPis (np+nf) (cv_type cv)) ;;
  guard (structCtorResidOk t lps np nf ni (snd cb)) Invalid CtorReturn ;;
  cq <- unwrap Unsupported CtorTelescope (openPisAtFvars np (cv_type cv) 0) ;;
  tq <- unwrap Unsupported FormerTelescope (openPisAtFvars np (cv_type cvTa) 0) ;;
  checkStructDomsAt ops env 0 (fst cq) (map fvarTypeD (fst tq)) np ;;
  xq <- unwrap Unsupported CtorTelescope (openPisAtFvars nf (snd cq) np) ;;
  guard (exprEq (getAppFn (snd xq)) (EConst t (map LParam lps)) &&
    exprListEq (firstn np (getAppArgs (snd xq))) (fst cq) &&
    (length (getAppArgs (snd xq)) =? np+ni)) Unsupported CtorOpenReturn ;;
  guard (forallb (fun x => CachedGuards.constsResolveFP env0 (fvarTypeD x)) (fst xq)) Unsupported FieldResolution ;;
  guard (forallb (CachedGuards.constsResolveFP env0) (skipn np (getAppArgs (snd xq)))) Invalid IndexResolution ;;
  sorts <- checkStructFieldSortsI ops env isProp large resSort np (fst xq) (skipn np (getAppArgs (snd xq))) nf ;;
  ret (cv,sorts).
Fixpoint checkSumCtors ops env0 env t lps np ni resSort isProp large cvTa cs : CheckCM (list (ConstantVal * nat) * list (list Level)) :=
  match cs with [] => ret ([],[]) | (cv,nf)::rest =>
    q <- checkSumCtor ops env0 env t lps np ni resSort isProp large cv nf cvTa ;;
    qs <- checkSumCtors ops env0 env t lps np ni resSort isProp large cvTa rest ;;
    ret ((fst q,nf)::fst qs,snd q::snd qs) end.
Fixpoint checkBlockCtors ops env0 env p members : CheckCM (list (list (ConstantVal * nat)) * list (list (list Level))) :=
  match members with [] => ret ([],[]) | (ms,cvTa)::rest =>
    q <- checkSumCtors ops env0 env (cv_name (B.ms_cvT ms)) (B.blockLps p) (B.bs_nP p) (B.ms_nIdx ms)
      (B.bs_resSort p) (B.bs_isProp p) (B.bs_large p) cvTa (B.ms_ctors ms) ;;
    qs <- checkBlockCtors ops env0 env p rest ;; ret (fst q::fst qs,snd q::snd qs) end.
Fixpoint checkBlockIdxSorts ops env p members : CheckCM (list (list Level)) :=
  match members with [] => ret [] | (ms,cvTa)::rest =>
    tq <- unwrap Internal FormerTelescope (openPisAtFvars (B.bs_nP p + B.ms_nIdx ms) (cv_type cvTa) 0) ;;
    sorts <- checkStructFieldSortsI ops env true false (B.bs_resSort p) (B.bs_nP p)
      (skipn (B.bs_nP p) (fst tq)) [] (B.ms_nIdx ms) ;;
    qs <- checkBlockIdxSorts ops env p rest ;; ret (sorts::qs) end.
Theorem formers_make:forall p rec cvs i env,
  consBlockInds p rec cvs i(SourceIndex.make env)=SourceIndex.make(B.consBlockInds p rec cvs i env).
Proof. intros p rec cvs;induction cvs as[|cv cvs ih];intros;[reflexivity|].
  cbn[consBlockInds B.consBlockInds];rewrite SourceIndex.push_make;apply ih. Qed.
Theorem constructors_make:forall np css env,
  consBlockCtors np css(SourceIndex.make env)=SourceIndex.make(B.consBlockCtors np css env).
Proof.
  assert(one:forall np cs env,consSumCtors np cs(SourceIndex.make env)=SourceIndex.make(B.consSumCtors np cs env)).
  { intros np cs;induction cs as[|[cv nf]cs ih];intro env;[reflexivity|].
    cbn[consSumCtors B.consSumCtors];rewrite SourceIndex.push_make;apply ih. }
  intros np css;induction css as[|cs css ih];intro env;[reflexivity|].
  cbn[consBlockCtors B.consBlockCtors];rewrite one;apply ih.
Qed.
End CachedBlockInstall.
Print Assumptions CachedBlockInstall.formers_make.
Print Assumptions CachedBlockInstall.constructors_make.
