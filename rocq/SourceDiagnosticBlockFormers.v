(** Actual indexed type-former validation with exact source messages,
    including normalized telescopes, mutual parameters and universe checks. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall SourceIndex CachedBlockInstall
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticGuards SourceDiagnosticValues ScanTypes.
Import ListNotations BlockInstallation SourceDiagnosticBlockOps.
Unset Implicit Arguments.
Module SourceDiagnosticBlockFormers.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module K:=CachedBlockInstall.
Module O:=SourceDiagnosticBlockOps.
Module B:=InductiveBlocks.
Module G:=SourceDiagnosticGuards.
Definition text:=ScanTypes.bytes.
Local Open Scope diagnostic_block_scope.
Definition checkConstantVal ops env cv:S.CheckCM unit:=
 guard(negb(isSome(SourceIndex.find env(cv_name cv))))Invalid DuplicateName(G.named("duplicate declaration "%string)cv);;
 guard(negb(Name_mem(cv_name cv)reservedBasisNames))Invalid ReservedName(G.named("reserved basis name "%string)cv);;
 guard(Name_nodup(cv_lparams cv))Invalid DuplicateLevels(G.named("duplicate universe parameters in "%string)cv);;
 guard(looseBVarsBounded 0(cv_type cv))Invalid LooseVariable(G.named("loose bound variable in type of "%string)cv);;
 guard(negb(hasFvar(cv_type cv)))Invalid FreeVariable(G.named("unexpected free variable in type of "%string)cv);;
 guard(allLevelParamsDefined(cv_lparams cv)(cv_type cv))Invalid UndeclaredLevel(G.named("undeclared universe parameter in type of "%string)cv);;
 S.lift(G.resolve env(G.named("type of "%string)cv)(cv_type cv));;
 st<-opInfer ops env 0(cv_type cv);;opEnsureSort ops env 0 st;;ret tt.
Fixpoint whnfTelescope ops env i n e : S.CheckCM (list Expr * Level) :=
  match n with
  | 0 => e' <- opWhnf ops env i e ;;
      match e' with ESort s => ret ([],s) | _ => fail Invalid FormerSort(text("direct sum: type former does not reduce to a sort after its parameters and indices"%string)) end
  | S n => e' <- opWhnf ops env i e ;;
      match e' with EForall dom body =>
        q <- whnfTelescope ops env (S i) n (instantiate1 body (EFVar i dom) 0) ;; ret (dom::fst q,snd q)
      | _ => fail Invalid FormerTelescope(text("direct sum: type former does not reduce to a telescope of its parameters and indices"%string)) end end.
Definition checkSumTele ops env cv n cv0 : S.CheckCM (ConstantVal * Level) :=
  match B.stripPis n (cv_type cv0) with
  | Some (_,ESort s) => ret (cv0,s)
  | _ => q <- whnfTelescope ops env 0 n (cv_type cv0) ;;
    let cv' := mkConstantVal (cv_name cv) (cv_lparams cv) (closeTelescope (fst q) 0 (ESort (snd q))) in
    checkConstantVal ops env cv' ;; ret (cv',snd q) end.
Definition checkBlockTele ops env np ms : S.CheckCM (ConstantVal * Level) :=
  checkConstantVal ops env (B.ms_cvT ms) ;;
  q <- checkSumTele ops env (B.ms_cvT ms) (np+B.ms_nIdx ms) (B.ms_cvT ms) ;;
  t <- unwrap Internal FormerTelescope(text("direct sum: type former telescope"%string)) (B.stripPis (np+B.ms_nIdx ms) (cv_type (fst q))) ;;
  match snd t with
  | ESort s => guard (Level_eqb s (snd q)) Internal FormerSort(text("direct sum: type former result sort"%string)) ;; ret q
  | _ => fail Internal FormerSort(text("direct sum: type former result sort"%string)) end.
Fixpoint checkBlockTeles ops env np members : S.CheckCM (list (ConstantVal * Level)) :=
  match members with [] => ret [] | ms::rest =>
    q <- checkBlockTele ops env np ms ;; qs <- checkBlockTeles ops env np rest ;; ret (q::qs) end.
Fixpoint checkDomsAt ops env kind indexText mismatchText off fvs doms n : S.CheckCM unit :=
  match n with 0 => ret tt | S j =>
    a <- unwrap Internal DomainIndex indexText (nth_error fvs j) ;;
    b <- unwrap Internal DomainIndex indexText (nth_error doms j) ;;
    ok <- opDefEq ops env (off+j) (fvarTypeD a) b ;;
    guard ok kind ParameterMismatch mismatchText ;; checkDomsAt ops env kind indexText mismatchText off fvs doms j end.
Definition checkStructDomsAt ops env := checkDomsAt ops env Unsupported(text("direct structure: domain index"%string))(text("direct structure: binder domain mismatch"%string)).
Definition checkBlockDomsAt ops env := checkDomsAt ops env Invalid(text("block: domain index"%string))(text("parameters of all inductive datatypes must match"%string)).
Fixpoint checkBlockAgree ops env np cv0 s0 cvs : S.CheckCM unit :=
  match cvs with [] => ret tt | (cv,s)::rest =>
    tq0 <- unwrap Internal FormerTelescope(text("block: type former telescope"%string)) (openPisAtFvars np (cv_type cv0) 0) ;;
    tq <- unwrap Invalid ParameterMismatch(text("parameters of all inductive datatypes must match"%string)) (openPisAtFvars np (cv_type cv) 0) ;;
    guard (List.length (fst tq) =? List.length (fst tq0)) Invalid ParameterMismatch(text("parameters of all inductive datatypes must match"%string)) ;;
    checkBlockDomsAt ops env 0 (fst tq) (map fvarTypeD (fst tq0)) np ;;
    eq <- liftFueled UniverseMismatch (UniverseCompare.isEquiv s s0) ;;
    guard eq Invalid UniverseMismatch(text("mutually inductive types must live in the same universe"%string)) ;; checkBlockAgree ops env np cv0 s0 rest end.
Definition checkBlockInds ops env p isRec : S.CheckCM (SourceIndex.Indexed * (list ConstantVal * B.BlockShape)) :=
  match B.bs_members p with [] => fail Internal NoFormer(text("block: no type former"%string)) | ms0::rest =>
    q <- checkBlockTele ops env (B.bs_nP p) ms0 ;;
    qs <- checkBlockTeles ops env (B.bs_nP p) rest ;;
    checkBlockAgree ops env (B.bs_nP p) (fst q) (snd q) qs ;;
    let p1 := B.withSort p (snd q) in let cvs := fst q :: map fst qs in
    ret (CachedBlockInstall.consBlockInds p1 isRec cvs 0 env,(cvs,p1)) end.

Section Correspondence.
Variables(r:O.Ops)(q:CachedBlockOps.CachedBlockOps.Ops).
Hypothesis Same:O.Related r q.
Theorem constant_refines fe cv:S.Refines(checkConstantVal r fe cv)(K.checkConstantVal q fe cv).
Proof.
 unfold checkConstantVal,K.checkConstantVal.
 do 6(apply S.bind_refines;[apply O.guard_refines|intro]).
 apply S.bind_refines;[apply SourceDiagnosticValues.lift_same;apply G.resolve_erase|intro].
 apply S.bind_refines;[apply(O.related_infer r q Same)|intro].
 apply S.bind_refines;[apply(O.related_sort r q Same)|intro;apply O.ret_refines].
Qed.
Theorem telescope_refines n:forall fe i e,S.Refines(whnfTelescope r fe i n e)(K.whnfTelescope q fe i n e).
Proof.
 induction n;intros fe i e;cbn[whnfTelescope K.whnfTelescope];apply S.bind_refines;[apply(O.related_whnf r q Same)| |apply(O.related_whnf r q Same)|].
 - intro w;destruct w;first[apply O.ret_refines|apply O.fail_refines].
 - intro w;destruct w;try apply O.fail_refines.
   apply S.bind_refines;[apply IHn|intro;apply O.ret_refines].
Qed.
Theorem sumTele_refines fe cv n cv0:S.Refines(checkSumTele r fe cv n cv0)(K.checkSumTele q fe cv n cv0).
Proof.
 unfold checkSumTele,K.checkSumTele;destruct(B.stripPis n(cv_type cv0))as[[ds e]|];[destruct e|];try apply O.ret_refines.
 all: apply S.bind_refines;[apply telescope_refines|intro];apply S.bind_refines;[apply constant_refines|intro;apply O.ret_refines].
Qed.
Theorem blockTele_refines fe np ms:S.Refines(checkBlockTele r fe np ms)(K.checkBlockTele q fe np ms).
Proof.
 unfold checkBlockTele,K.checkBlockTele;apply S.bind_refines;[apply constant_refines|intro].
 apply S.bind_refines;[apply sumTele_refines|intro normalized].
 apply S.bind_refines;[apply O.unwrap_refines|intros[ds e]];cbn[snd];destruct e;try apply O.fail_refines.
 apply S.bind_refines;[apply O.guard_refines|intro;apply O.ret_refines].
Qed.
Theorem teles_refine members:forall fe np,S.Refines(checkBlockTeles r fe np members)(K.checkBlockTeles q fe np members).
Proof.
 induction members;intros;[apply O.ret_refines|].
 cbn[checkBlockTeles K.checkBlockTeles];apply S.bind_refines;[apply blockTele_refines|intro].
 apply S.bind_refines;[apply IHmembers|intro;apply O.ret_refines].
Qed.
Theorem doms_refine n:forall fe kind indexText mismatchText off fvs doms,
 S.Refines(checkDomsAt r fe kind indexText mismatchText off fvs doms n)(K.checkDomsAt q fe kind off fvs doms n).
Proof.
 induction n;intros;[apply O.ret_refines|].
 cbn[checkDomsAt K.checkDomsAt].
 do 2(apply S.bind_refines;[apply O.unwrap_refines|intro]).
 apply S.bind_refines;[apply(O.related_defeq r q Same)|intro].
 apply S.bind_refines;[apply O.guard_refines|intro;apply IHn].
Qed.
Theorem agree_refines cvs:forall fe np cv0 s0,S.Refines(checkBlockAgree r fe np cv0 s0 cvs)(K.checkBlockAgree q fe np cv0 s0 cvs).
Proof.
 induction cvs as[|[cv s]rest IH];intros;[apply O.ret_refines|].
 cbn[checkBlockAgree K.checkBlockAgree].
 do 2(apply S.bind_refines;[apply O.unwrap_refines|intro]).
 apply S.bind_refines;[apply O.guard_refines|intro].
 apply S.bind_refines;[apply doms_refine|intro].
 apply S.bind_refines;[apply O.fueled_refines|intro].
 apply S.bind_refines;[apply O.guard_refines|intro;apply IH].
Qed.
Theorem inds_refine fe p isRec:S.Refines(checkBlockInds r fe p isRec)(K.checkBlockInds q fe p isRec).
Proof.
 unfold checkBlockInds,K.checkBlockInds;destruct(B.bs_members p);[apply O.fail_refines|].
 apply S.bind_refines;[apply blockTele_refines|intro].
 apply S.bind_refines;[apply teles_refine|intro].
 apply S.bind_refines;[apply agree_refines|intro;apply O.ret_refines].
Qed.
End Correspondence.
End SourceDiagnosticBlockFormers.
Print Assumptions SourceDiagnosticBlockFormers.inds_refine.
