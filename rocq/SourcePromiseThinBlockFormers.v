(** General inductive former checks as actual deferred-query programs.
    Normalized telescopes, universe failures, cache transitions and local
    declaration order agree with the full diagnostic checker. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall SourceIndex CachedBlockInstall
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockFormers SourceDiagnosticGuards ScanTypes
 SourcePromiseState SourcePromiseBlockOps SourcePromiseBlockLists SourcePromiseLocalIndex SourcePromiseMappedState
 SourcePromiseQueryGuard SourcePromiseGuardQueries SourcePromiseDiagnosticGuards SourcePromiseQueryProgram.
Import ListNotations BlockInstallation SourcePromiseBlockOps.
Unset Implicit Arguments.
Module SourcePromiseThinBlockFormers.
Module S:=SourcePromiseState.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Local Open Scope promise_block_scope.
Definition checkConstantVal ops cv:S.CheckCM unit:=
 SourcePromiseQueryGuard.guard(SourcePromiseGuardQueries.test(cv_name cv)(fun found=>negb(isSome found)))Invalid DuplicateName(SourceDiagnosticGuards.named("duplicate declaration "%string)cv);;
 guard(negb(Name_mem(cv_name cv)reservedBasisNames))Invalid ReservedName(SourceDiagnosticGuards.named("reserved basis name "%string)cv);;
 guard(Name_nodup(cv_lparams cv))Invalid DuplicateLevels(SourceDiagnosticGuards.named("duplicate universe parameters in "%string)cv);;
 guard(looseBVarsBounded 0(cv_type cv))Invalid LooseVariable(SourceDiagnosticGuards.named("loose bound variable in type of "%string)cv);;
 guard(negb(hasFvar(cv_type cv)))Invalid FreeVariable(SourceDiagnosticGuards.named("unexpected free variable in type of "%string)cv);;
 guard(allLevelParamsDefined(cv_lparams cv)(cv_type cv))Invalid UndeclaredLevel(SourceDiagnosticGuards.named("undeclared universe parameter in type of "%string)cv);;
 S.query(SourcePromiseDiagnosticGuards.resolve(SourceDiagnosticGuards.named("type of "%string)cv)(cv_type cv));;
 st<-opInfer ops 0(cv_type cv);;opEnsureSort ops 0 st;;ret tt.
Fixpoint whnfTelescope ops i n e : S.CheckCM (list Expr * Level) :=
  match n with
  | 0 => e' <- opWhnf ops i e ;;
      match e' with ESort s => ret ([],s) | _ => fail Invalid FormerSort(text("direct sum: type former does not reduce to a sort after its parameters and indices"%string)) end
  | S n => e' <- opWhnf ops i e ;;
      match e' with EForall dom body =>
        q <- whnfTelescope ops (S i) n (instantiate1 body (EFVar i dom) 0) ;; ret (dom::fst q,snd q)
      | _ => fail Invalid FormerTelescope(text("direct sum: type former does not reduce to a telescope of its parameters and indices"%string)) end end.
Definition checkSumTele ops cv n cv0 : S.CheckCM (ConstantVal * Level) :=
  match B.stripPis n (cv_type cv0) with
  | Some (_,ESort s) => ret (cv0,s)
  | _ => q <- whnfTelescope ops 0 n (cv_type cv0) ;;
    let cv' := mkConstantVal (cv_name cv) (cv_lparams cv) (closeTelescope (fst q) 0 (ESort (snd q))) in
    checkConstantVal ops cv' ;; ret (cv',snd q) end.
Definition checkBlockTele ops np ms : S.CheckCM (ConstantVal * Level) :=
  checkConstantVal ops (B.ms_cvT ms) ;;
  q <- checkSumTele ops (B.ms_cvT ms) (np+B.ms_nIdx ms) (B.ms_cvT ms) ;;
  t <- unwrap Internal FormerTelescope(text("direct sum: type former telescope"%string)) (B.stripPis (np+B.ms_nIdx ms) (cv_type (fst q))) ;;
  match snd t with
  | ESort s => guard (Level_eqb s (snd q)) Internal FormerSort(text("direct sum: type former result sort"%string)) ;; ret q
  | _ => fail Internal FormerSort(text("direct sum: type former result sort"%string)) end.
Fixpoint checkBlockTeles ops np members : S.CheckCM (list (ConstantVal * Level)) :=
  match members with [] => ret [] | ms::rest =>
    q <- checkBlockTele ops np ms ;; qs <- checkBlockTeles ops np rest ;; ret (q::qs) end.
Fixpoint checkDomsAt ops kind indexText mismatchText off fvs doms n : S.CheckCM unit :=
  match n with 0 => ret tt | S j =>
    a <- unwrap Internal DomainIndex indexText (nth_error fvs j) ;;
    b <- unwrap Internal DomainIndex indexText (nth_error doms j) ;;
    ok <- opDefEq ops (off+j) (fvarTypeD a) b ;;
    guard ok kind ParameterMismatch mismatchText ;; checkDomsAt ops kind indexText mismatchText off fvs doms j end.
Definition checkStructDomsAt ops := checkDomsAt ops Unsupported(text("direct structure: domain index"%string))(text("direct structure: binder domain mismatch"%string)).
Definition checkBlockDomsAt ops := checkDomsAt ops Invalid(text("block: domain index"%string))(text("parameters of all inductive datatypes must match"%string)).
Fixpoint checkBlockAgree ops np cv0 s0 cvs : S.CheckCM unit :=
  match cvs with [] => ret tt | (cv,s)::rest =>
    tq0 <- unwrap Internal FormerTelescope(text("block: type former telescope"%string)) (openPisAtFvars np (cv_type cv0) 0) ;;
    tq <- unwrap Invalid ParameterMismatch(text("parameters of all inductive datatypes must match"%string)) (openPisAtFvars np (cv_type cv) 0) ;;
    guard (List.length (fst tq) =? List.length (fst tq0)) Invalid ParameterMismatch(text("parameters of all inductive datatypes must match"%string)) ;;
    checkBlockDomsAt ops 0 (fst tq) (map fvarTypeD (fst tq0)) np ;;
    eq <- liftFueled UniverseMismatch (UniverseCompare.isEquiv s s0) ;;
    guard eq Invalid UniverseMismatch(text("mutually inductive types must live in the same universe"%string)) ;; checkBlockAgree ops np cv0 s0 rest end.
Definition checkBlockInds ops p isRec : S.CheckCM (list ConstantInfo * (list ConstantVal * B.BlockShape)) :=
  match B.bs_members p with [] => fail Internal NoFormer(text("block: no type former"%string)) | ms0::rest =>
    q <- checkBlockTele ops (B.bs_nP p) ms0 ;;
    qs <- checkBlockTeles ops (B.bs_nP p) rest ;;
    checkBlockAgree ops (B.bs_nP p) (fst q) (snd q) qs ;;
    let p1 := B.withSort p (snd q) in let cvs := fst q :: map fst qs in
    ret (SourcePromiseBlockLists.formers p1 isRec cvs 0 [],(cvs,p1)) end.

Section Correspondence.
Variable fe:SourceIndex.Indexed.
Variables(r:SourcePromiseBlockOps.Ops)(q:SourceDiagnosticBlockOps.Ops).
Hypothesis Same:SourcePromiseBlockOps.Related fe r q.
Theorem constant_same cv:S.Same fe(checkConstantVal r cv)(SourceDiagnosticBlockFormers.checkConstantVal q fe cv).
Proof.
 unfold checkConstantVal,SourceDiagnosticBlockFormers.checkConstantVal.
 apply S.bind_same;[apply SourcePromiseQueryGuard.same;reflexivity|intro].
 do 5(apply S.bind_same;[apply SourcePromiseBlockOps.guard_same|intro]).
 apply S.bind_same;[rewrite<-SourcePromiseDiagnosticGuards.resolve_exact;apply S.query_same|intro].
 apply S.bind_same;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|intro].
 apply S.bind_same;[apply(SourcePromiseBlockOps.related_sort fe r q Same)|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem telescope_same n:forall i e,S.Same fe(whnfTelescope r i n e)(SourceDiagnosticBlockFormers.whnfTelescope q fe i n e).
Proof.
 induction n;intros i e;cbn[whnfTelescope SourceDiagnosticBlockFormers.whnfTelescope];apply S.bind_same;[apply(SourcePromiseBlockOps.related_whnf fe r q Same)| |apply(SourcePromiseBlockOps.related_whnf fe r q Same)|].
 - intro w;destruct w;first[apply SourcePromiseBlockOps.ret_same|apply SourcePromiseBlockOps.fail_same].
 - intro w;destruct w;try apply SourcePromiseBlockOps.fail_same.
   apply S.bind_same;[apply IHn|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem sumTele_same cv n cv0:S.Same fe(checkSumTele r cv n cv0)(SourceDiagnosticBlockFormers.checkSumTele q fe cv n cv0).
Proof.
 unfold checkSumTele,SourceDiagnosticBlockFormers.checkSumTele;destruct(B.stripPis n(cv_type cv0))as[[ds e]|];[destruct e|];try apply SourcePromiseBlockOps.ret_same.
 all: apply S.bind_same;[apply telescope_same|intro];apply S.bind_same;[apply constant_same|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem blockTele_same np ms:S.Same fe(checkBlockTele r np ms)(SourceDiagnosticBlockFormers.checkBlockTele q fe np ms).
Proof.
 unfold checkBlockTele,SourceDiagnosticBlockFormers.checkBlockTele;apply S.bind_same;[apply constant_same|intro].
 apply S.bind_same;[apply sumTele_same|intro normalized].
 apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intros[ds e]];cbn[snd];destruct e;try apply SourcePromiseBlockOps.fail_same.
 apply S.bind_same;[apply SourcePromiseBlockOps.guard_same|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem teles_same members:forall np,S.Same fe(checkBlockTeles r np members)(SourceDiagnosticBlockFormers.checkBlockTeles q fe np members).
Proof.
 induction members;intros;[apply SourcePromiseBlockOps.ret_same|].
 cbn[checkBlockTeles SourceDiagnosticBlockFormers.checkBlockTeles];apply S.bind_same;[apply blockTele_same|intro].
 apply S.bind_same;[apply IHmembers|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem doms_same n:forall kind indexText mismatchText off fvs doms,
 S.Same fe(checkDomsAt r kind indexText mismatchText off fvs doms n)(SourceDiagnosticBlockFormers.checkDomsAt q fe kind indexText mismatchText off fvs doms n).
Proof.
 induction n;intros;[apply SourcePromiseBlockOps.ret_same|].
 cbn[checkDomsAt SourceDiagnosticBlockFormers.checkDomsAt].
 do 2(apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intro]).
 apply S.bind_same;[apply(SourcePromiseBlockOps.related_defeq fe r q Same)|intro].
 apply S.bind_same;[apply SourcePromiseBlockOps.guard_same|intro;apply IHn].
Qed.
Theorem agree_same cvs:forall np cv0 s0,S.Same fe(checkBlockAgree r np cv0 s0 cvs)(SourceDiagnosticBlockFormers.checkBlockAgree q fe np cv0 s0 cvs).
Proof.
 induction cvs as[|[cv s]rest IH];intros;[apply SourcePromiseBlockOps.ret_same|].
 cbn[checkBlockAgree SourceDiagnosticBlockFormers.checkBlockAgree].
 do 2(apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intro]).
 apply S.bind_same;[apply SourcePromiseBlockOps.guard_same|intro].
 apply S.bind_same;[apply doms_same|intro].
 apply S.bind_same;[apply SourcePromiseBlockOps.fueled_same|intro].
 apply S.bind_same;[apply SourcePromiseBlockOps.guard_same|intro;apply IH].
Qed.
Definition installed(pair:list ConstantInfo*(list ConstantVal*B.BlockShape)):=
 (SourcePromiseLocalIndex.extend fe(fst pair),snd pair).
Theorem inds_same p isRec:SourcePromiseMappedState.Mapped _ _ fe installed
 (checkBlockInds r p isRec)(SourceDiagnosticBlockFormers.checkBlockInds q fe p isRec).
Proof.
 unfold checkBlockInds,SourceDiagnosticBlockFormers.checkBlockInds;destruct(B.bs_members p).
 - intro cache;reflexivity.
 - apply SourcePromiseMappedState.bind_same;[apply blockTele_same|intro normalized].
   apply SourcePromiseMappedState.bind_same;[apply teles_same|intro rest].
   apply SourcePromiseMappedState.bind_same;[apply agree_same|intro ignored].
   intro cache.
   change (SourceDiagnosticResult.ret
     ((SourcePromiseLocalIndex.extend fe(SourcePromiseBlockLists.formers
       (B.withSort p(snd normalized))isRec(fst normalized::map fst rest)0 []),
       (fst normalized::map fst rest,B.withSort p(snd normalized))),cache)=
     SourceDiagnosticResult.ret
     ((CachedBlockInstall.consBlockInds(B.withSort p(snd normalized))isRec
       (fst normalized::map fst rest)0 fe,
       (fst normalized::map fst rest,B.withSort p(snd normalized))),cache)).
   rewrite SourcePromiseBlockLists.formers_exact;reflexivity.
Qed.
End Correspondence.
End SourcePromiseThinBlockFormers.
