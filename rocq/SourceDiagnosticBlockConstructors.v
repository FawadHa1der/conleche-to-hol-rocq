(** Actual source constructor and index-sort diagnostics, retaining the
    distinction between invalid return types and unsupported telescope shapes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall SourceIndex CachedGuards CachedBlockInstall
 SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockFormers ScanTypes.
Import ListNotations BlockInstallation SourceDiagnosticBlockOps SourceDiagnosticBlockFormers.
Unset Implicit Arguments.
Module SourceDiagnosticBlockConstructors.
Module S:=SourceDiagnosticState.
Module K:=CachedBlockInstall.
Module O:=SourceDiagnosticBlockOps.
Module F:=SourceDiagnosticBlockFormers.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Local Open Scope diagnostic_block_scope.
Fixpoint checkStructFieldSortsI ops env isProp (large : bool) s np fvs idxArgs n : S.CheckCM (list Level) :=
  match n with 0 => ret [] | S j =>
    fv <- unwrap Internal FieldIndex(text("direct sum: field index"%string)) (nth_error fvs j) ;;
    ty <- opInfer ops env (np+j) (fvarTypeD fv) ;;
    u <- opEnsureSort ops env (np+j) ty ;;
    (if negb isProp then
       ok <- liftFueled FieldUniverse (UniverseCompare.leq u s) ;; guard ok Invalid FieldUniverse(text("direct sum: field universe too large"%string))
     else if large then guard (B.levelIsProp u || existsb (exprEq fv) idxArgs) Invalid LargePropElimination(text("direct sum: large eliminator with a non-propositional field outside the indices"%string))
     else ret tt) ;;
    us <- checkStructFieldSortsI ops env isProp large s np fvs idxArgs j ;; ret (us++[u]) end.
Definition checkSumCtor ops env0 env t lps np ni resSort isProp large cv nf cvTa : S.CheckCM (ConstantVal * list Level) :=
  checkConstantVal ops env cv ;;
  cb <- unwrap Unsupported CtorTelescope(text("direct sum: constructor telescope"%string)) (B.stripPis (np+nf) (cv_type cv)) ;;
  guard (structCtorResidOk t lps np nf ni (snd cb)) Invalid CtorReturn(text("direct sum: invalid constructor return type"%string)) ;;
  cq <- unwrap Unsupported CtorTelescope(text("direct sum: constructor telescope"%string)) (openPisAtFvars np (cv_type cv) 0) ;;
  tq <- unwrap Unsupported FormerTelescope(text("direct sum: type former telescope"%string)) (openPisAtFvars np (cv_type cvTa) 0) ;;
  checkStructDomsAt ops env 0 (fst cq) (map fvarTypeD (fst tq)) np ;;
  xq <- unwrap Unsupported CtorTelescope(text("direct sum: constructor field telescope"%string)) (openPisAtFvars nf (snd cq) np) ;;
  guard (exprEq (getAppFn (snd xq)) (EConst t (map LParam lps)) &&
    exprListEq (firstn np (getAppArgs (snd xq))) (fst cq) &&
    (List.length (getAppArgs (snd xq)) =? np+ni)) Unsupported CtorOpenReturn(text("direct sum: opened constructor residual"%string)) ;;
  guard (forallb (fun x => CachedGuards.constsResolveFP env0 (fvarTypeD x)) (fst xq)) Unsupported FieldResolution(text("direct sum: field domain after the block"%string)) ;;
  guard (forallb (CachedGuards.constsResolveFP env0) (skipn np (getAppArgs (snd xq)))) Invalid IndexResolution(text("direct sum: index expression mentions the block"%string)) ;;
  sorts <- checkStructFieldSortsI ops env isProp large resSort np (fst xq) (skipn np (getAppArgs (snd xq))) nf ;;
  ret (cv,sorts).
Fixpoint checkSumCtors ops env0 env t lps np ni resSort isProp large cvTa cs : S.CheckCM (list (ConstantVal * nat) * list (list Level)) :=
  match cs with [] => ret ([],[]) | (cv,nf)::rest =>
    q <- checkSumCtor ops env0 env t lps np ni resSort isProp large cv nf cvTa ;;
    qs <- checkSumCtors ops env0 env t lps np ni resSort isProp large cvTa rest ;;
    ret ((fst q,nf)::fst qs,snd q::snd qs) end.
Fixpoint checkBlockCtors ops env0 env p members : S.CheckCM (list (list (ConstantVal * nat)) * list (list (list Level))) :=
  match members with [] => ret ([],[]) | (ms,cvTa)::rest =>
    q <- checkSumCtors ops env0 env (cv_name (B.ms_cvT ms)) (B.blockLps p) (B.bs_nP p) (B.ms_nIdx ms)
      (B.bs_resSort p) (B.bs_isProp p) (B.bs_large p) cvTa (B.ms_ctors ms) ;;
    qs <- checkBlockCtors ops env0 env p rest ;; ret (fst q::fst qs,snd q::snd qs) end.
Fixpoint checkBlockIdxSorts ops env p members : S.CheckCM (list (list Level)) :=
  match members with [] => ret [] | (ms,cvTa)::rest =>
    tq <- unwrap Internal FormerTelescope(text("direct rec: type former telescope"%string)) (openPisAtFvars (B.bs_nP p + B.ms_nIdx ms) (cv_type cvTa) 0) ;;
    sorts <- checkStructFieldSortsI ops env true false (B.bs_resSort p) (B.bs_nP p)
      (skipn (B.bs_nP p) (fst tq)) [] (B.ms_nIdx ms) ;;
    qs <- checkBlockIdxSorts ops env p rest ;; ret (sorts::qs) end.

Section Correspondence.
Variables(r:O.Ops)(q:CachedBlockOps.CachedBlockOps.Ops).
Hypothesis Same:O.Related r q.
Theorem fieldSorts_refine n:forall fe isProp large s np fvs idxArgs,
 S.Refines(checkStructFieldSortsI r fe isProp large s np fvs idxArgs n)(K.checkStructFieldSortsI q fe isProp large s np fvs idxArgs n).
Proof.
 induction n;intros;[apply O.ret_refines|].
 cbn[checkStructFieldSortsI K.checkStructFieldSortsI].
 apply S.bind_refines;[apply O.unwrap_refines|intro].
 apply S.bind_refines;[apply(O.related_infer r q Same)|intro].
 apply S.bind_refines;[apply(O.related_sort r q Same)|intro].
 apply S.bind_refines.
 - destruct(negb isProp).
   + apply S.bind_refines;[apply O.fueled_refines|intro;apply O.guard_refines].
   + destruct large;[apply O.guard_refines|apply O.ret_refines].
 - intro;apply S.bind_refines;[apply IHn|intro;apply O.ret_refines].
Qed.
Theorem sumCtor_refines fe0 fe t lps np ni resSort isProp large cv nf cvTa:
 S.Refines(checkSumCtor r fe0 fe t lps np ni resSort isProp large cv nf cvTa)(K.checkSumCtor q fe0 fe t lps np ni resSort isProp large cv nf cvTa).
Proof.
 unfold checkSumCtor,K.checkSumCtor.
 apply S.bind_refines;[apply F.constant_refines;exact Same|intro].
 apply S.bind_refines;[apply O.unwrap_refines|intro].
 apply S.bind_refines;[apply O.guard_refines|intro].
 do 2(apply S.bind_refines;[apply O.unwrap_refines|intro]).
 apply S.bind_refines;[apply F.doms_refine;exact Same|intro].
 apply S.bind_refines;[apply O.unwrap_refines|intro].
 do 3(apply S.bind_refines;[apply O.guard_refines|intro]).
 apply S.bind_refines;[apply fieldSorts_refine|intro;apply O.ret_refines].
Qed.
Theorem sumCtors_refine cs:forall fe0 fe t lps np ni resSort isProp large cvTa,
 S.Refines(checkSumCtors r fe0 fe t lps np ni resSort isProp large cvTa cs)(K.checkSumCtors q fe0 fe t lps np ni resSort isProp large cvTa cs).
Proof.
 induction cs as[|[cv nf]rest IH];intros;[apply O.ret_refines|].
 cbn[checkSumCtors K.checkSumCtors];apply S.bind_refines;[apply sumCtor_refines|intro].
 apply S.bind_refines;[apply IH|intro;apply O.ret_refines].
Qed.
Theorem blockCtors_refine members:forall fe0 fe p,
 S.Refines(checkBlockCtors r fe0 fe p members)(K.checkBlockCtors q fe0 fe p members).
Proof.
 induction members as[|[ms cvTa]rest IH];intros;[apply O.ret_refines|].
 cbn[checkBlockCtors K.checkBlockCtors];apply S.bind_refines;[apply sumCtors_refine|intro].
 apply S.bind_refines;[apply IH|intro;apply O.ret_refines].
Qed.
Theorem idxSorts_refine members:forall fe p,
 S.Refines(checkBlockIdxSorts r fe p members)(K.checkBlockIdxSorts q fe p members).
Proof.
 induction members as[|[ms cvTa]rest IH];intros;[apply O.ret_refines|].
 cbn[checkBlockIdxSorts K.checkBlockIdxSorts];apply S.bind_refines;[apply O.unwrap_refines|intro].
 apply S.bind_refines;[apply fieldSorts_refine|intro].
 apply S.bind_refines;[apply IH|intro;apply O.ret_refines].
Qed.
End Correspondence.
End SourceDiagnosticBlockConstructors.
Print Assumptions SourceDiagnosticBlockConstructors.blockCtors_refine.
Print Assumptions SourceDiagnosticBlockConstructors.idxSorts_refine.
