(** Actual constructor checks with deferred field/index resolution.
    The source's shared former environment and short-circuit failures are
    retained, including unsupported telescopes and large elimination. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall SourceIndex CachedGuards
 SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockConstructors ScanTypes
 SourcePromiseState SourcePromiseBlockOps SourcePromiseThinBlockFormers SourcePromiseQueryProgram
 SourcePromiseQueryGuard SourcePromiseGuardQueries SourcePromiseReductionQueries.
Import ListNotations BlockInstallation SourcePromiseBlockOps SourcePromiseThinBlockFormers.
Unset Implicit Arguments.
Module SourcePromiseThinBlockConstructors.
Module S:=SourcePromiseState.
Module B:=InductiveBlocks.
Module Q:=SourcePromiseQueryProgram.
Definition text:=ScanTypes.bytes.
Local Open Scope promise_block_scope.
Fixpoint checkStructFieldSortsI ops isProp (large : bool) s np fvs idxArgs n : S.CheckCM (list Level) :=
  match n with 0 => ret [] | S j =>
    fv <- unwrap Internal FieldIndex(text("direct sum: field index"%string)) (nth_error fvs j) ;;
    ty <- opInfer ops (np+j) (fvarTypeD fv) ;;
    u <- opEnsureSort ops (np+j) ty ;;
    (if negb isProp then
       ok <- liftFueled FieldUniverse (UniverseCompare.leq u s) ;; guard ok Invalid FieldUniverse(text("direct sum: field universe too large"%string))
     else if large then guard (B.levelIsProp u || existsb (exprEq fv) idxArgs) Invalid LargePropElimination(text("direct sum: large eliminator with a non-propositional field outside the indices"%string))
     else ret tt) ;;
    us <- checkStructFieldSortsI ops isProp large s np fvs idxArgs j ;; ret (us++[u]) end.
Definition checkSumCtor ops t lps np ni resSort isProp large cv nf cvTa : S.CheckCM (ConstantVal * list Level) :=
  checkConstantVal ops cv ;;
  cb <- unwrap Unsupported CtorTelescope(text("direct sum: constructor telescope"%string)) (B.stripPis (np+nf) (cv_type cv)) ;;
  guard (structCtorResidOk t lps np nf ni (snd cb)) Invalid CtorReturn(text("direct sum: invalid constructor return type"%string)) ;;
  cq <- unwrap Unsupported CtorTelescope(text("direct sum: constructor telescope"%string)) (openPisAtFvars np (cv_type cv) 0) ;;
  tq <- unwrap Unsupported FormerTelescope(text("direct sum: type former telescope"%string)) (openPisAtFvars np (cv_type cvTa) 0) ;;
  checkStructDomsAt ops 0 (fst cq) (map fvarTypeD (fst tq)) np ;;
  xq <- unwrap Unsupported CtorTelescope(text("direct sum: constructor field telescope"%string)) (openPisAtFvars nf (snd cq) np) ;;
  guard (exprEq (getAppFn (snd xq)) (EConst t (map LParam lps)) &&
    exprListEq (firstn np (getAppArgs (snd xq))) (fst cq) &&
    (List.length (getAppArgs (snd xq)) =? np+ni)) Unsupported CtorOpenReturn(text("direct sum: opened constructor residual"%string)) ;;
  SourcePromiseQueryGuard.guard (SourcePromiseReductionQueries.all (fun x => SourcePromiseGuardQueries.resolution (fvarTypeD x)) (fst xq)) Unsupported FieldResolution(text("direct sum: field domain after the block"%string)) ;;
  SourcePromiseQueryGuard.guard (SourcePromiseReductionQueries.all SourcePromiseGuardQueries.resolution (skipn np (getAppArgs (snd xq)))) Invalid IndexResolution(text("direct sum: index expression mentions the block"%string)) ;;
  sorts <- checkStructFieldSortsI ops isProp large resSort np (fst xq) (skipn np (getAppArgs (snd xq))) nf ;;
  ret (cv,sorts).
Fixpoint checkSumCtors ops t lps np ni resSort isProp large cvTa cs : S.CheckCM (list (ConstantVal * nat) * list (list Level)) :=
  match cs with [] => ret ([],[]) | (cv,nf)::rest =>
    q <- checkSumCtor ops t lps np ni resSort isProp large cv nf cvTa ;;
    qs <- checkSumCtors ops t lps np ni resSort isProp large cvTa rest ;;
    ret ((fst q,nf)::fst qs,snd q::snd qs) end.
Fixpoint checkBlockCtors ops p members : S.CheckCM (list (list (ConstantVal * nat)) * list (list (list Level))) :=
  match members with [] => ret ([],[]) | (ms,cvTa)::rest =>
    q <- checkSumCtors ops (cv_name (B.ms_cvT ms)) (B.blockLps p) (B.bs_nP p) (B.ms_nIdx ms)
      (B.bs_resSort p) (B.bs_isProp p) (B.bs_large p) cvTa (B.ms_ctors ms) ;;
    qs <- checkBlockCtors ops p rest ;; ret (fst q::fst qs,snd q::snd qs) end.
Fixpoint checkBlockIdxSorts ops p members : S.CheckCM (list (list Level)) :=
  match members with [] => ret [] | (ms,cvTa)::rest =>
    tq <- unwrap Internal FormerTelescope(text("direct rec: type former telescope"%string)) (openPisAtFvars (B.bs_nP p + B.ms_nIdx ms) (cv_type cvTa) 0) ;;
    sorts <- checkStructFieldSortsI ops true false (B.bs_resSort p) (B.bs_nP p)
      (skipn (B.bs_nP p) (fst tq)) [] (B.ms_nIdx ms) ;;
    qs <- checkBlockIdxSorts ops p rest ;; ret (sorts::qs) end.

Lemma resolution_exact fe es:Q.interpret bool
 (SourcePromiseReductionQueries.all SourcePromiseGuardQueries.resolution es)
 (SourceIndex.find fe)(SourceIndex.rawTable fe)=forallb(CachedGuards.constsResolveFP fe)es.
Proof. rewrite SourcePromiseReductionQueries.all_exact;induction es;[reflexivity|cbn[forallb];rewrite SourcePromiseGuardQueries.resolution_exact,IHes;reflexivity]. Qed.
Lemma domains_exact fe es:Q.interpret bool
 (SourcePromiseReductionQueries.all(fun x=>SourcePromiseGuardQueries.resolution(fvarTypeD x))es)
 (SourceIndex.find fe)(SourceIndex.rawTable fe)=forallb(fun x=>CachedGuards.constsResolveFP fe(fvarTypeD x))es.
Proof. rewrite SourcePromiseReductionQueries.all_exact;induction es;[reflexivity|cbn[forallb];rewrite SourcePromiseGuardQueries.resolution_exact,IHes;reflexivity]. Qed.
Section Correspondence.
Variable fe:SourceIndex.Indexed.
Variables(r:SourcePromiseBlockOps.Ops)(q:SourceDiagnosticBlockOps.Ops).
Hypothesis Same:SourcePromiseBlockOps.Related fe r q.
Theorem fieldSorts_same n:forall isProp large s np fvs idxArgs,
 S.Same fe(checkStructFieldSortsI r isProp large s np fvs idxArgs n)(SourceDiagnosticBlockConstructors.checkStructFieldSortsI q fe isProp large s np fvs idxArgs n).
Proof.
 induction n;intros;[apply SourcePromiseBlockOps.ret_same|].
 cbn[checkStructFieldSortsI SourceDiagnosticBlockConstructors.checkStructFieldSortsI].
 apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intro].
 apply S.bind_same;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|intro].
 apply S.bind_same;[apply(SourcePromiseBlockOps.related_sort fe r q Same)|intro].
 apply S.bind_same.
 - destruct(negb isProp).
   + apply S.bind_same;[apply SourcePromiseBlockOps.fueled_same|intro;apply SourcePromiseBlockOps.guard_same].
   + destruct large;[apply SourcePromiseBlockOps.guard_same|apply SourcePromiseBlockOps.ret_same].
 - intro;apply S.bind_same;[apply IHn|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem sumCtor_same t lps np ni resSort isProp large cv nf cvTa:
 S.Same fe(checkSumCtor r t lps np ni resSort isProp large cv nf cvTa)(SourceDiagnosticBlockConstructors.checkSumCtor q fe fe t lps np ni resSort isProp large cv nf cvTa).
Proof.
 unfold checkSumCtor,SourceDiagnosticBlockConstructors.checkSumCtor.
 apply S.bind_same;[apply SourcePromiseThinBlockFormers.constant_same;exact Same|intro].
 apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intro].
 apply S.bind_same;[apply SourcePromiseBlockOps.guard_same|intro].
 do 2(apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intro]).
 apply S.bind_same;[apply SourcePromiseThinBlockFormers.doms_same;exact Same|intro].
 apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intro].
 apply S.bind_same;[apply SourcePromiseBlockOps.guard_same|intro].
 apply S.bind_same;[apply SourcePromiseQueryGuard.same;apply domains_exact|intro].
 apply S.bind_same;[apply SourcePromiseQueryGuard.same;apply resolution_exact|intro].
 apply S.bind_same;[apply fieldSorts_same|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem sumCtors_same cs:forall t lps np ni resSort isProp large cvTa,
 S.Same fe(checkSumCtors r t lps np ni resSort isProp large cvTa cs)(SourceDiagnosticBlockConstructors.checkSumCtors q fe fe t lps np ni resSort isProp large cvTa cs).
Proof.
 induction cs as[|[cv nf]rest IH];intros;[apply SourcePromiseBlockOps.ret_same|].
 cbn[checkSumCtors SourceDiagnosticBlockConstructors.checkSumCtors];apply S.bind_same;[apply sumCtor_same|intro].
 apply S.bind_same;[apply IH|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem blockCtors_same members:forall p,
 S.Same fe(checkBlockCtors r p members)(SourceDiagnosticBlockConstructors.checkBlockCtors q fe fe p members).
Proof.
 induction members as[|[ms cvTa]rest IH];intros;[apply SourcePromiseBlockOps.ret_same|].
 cbn[checkBlockCtors SourceDiagnosticBlockConstructors.checkBlockCtors];apply S.bind_same;[apply sumCtors_same|intro].
 apply S.bind_same;[apply IH|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem idxSorts_same members:forall p,
 S.Same fe(checkBlockIdxSorts r p members)(SourceDiagnosticBlockConstructors.checkBlockIdxSorts q fe p members).
Proof.
 induction members as[|[ms cvTa]rest IH];intros;[apply SourcePromiseBlockOps.ret_same|].
 cbn[checkBlockIdxSorts SourceDiagnosticBlockConstructors.checkBlockIdxSorts];apply S.bind_same;[apply SourcePromiseBlockOps.unwrap_same|intro].
 apply S.bind_same;[apply fieldSorts_same|intro].
 apply S.bind_same;[apply IH|intro;apply SourcePromiseBlockOps.ret_same].
Qed.
End Correspondence.
End SourcePromiseThinBlockConstructors.
