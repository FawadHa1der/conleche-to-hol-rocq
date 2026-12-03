(* Literal indexed constructor validation. The source's rejected return
   shape, unsupported opened shape, old-environment resolution guards,
   parameter comparisons and both Prop universe branches retain their
   order. Field frames are consequences of the checked telescope. *)
open Con_leche;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_block_former;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_field_sorts;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_cached_resolution_walk;;
open Source_cached_bulk_step_joins;;
open Source_fuel_run_composition;;
open Source_block_constructors;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_open_field_frames;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_SUM_CTOR = new_definition
 `source_actualCachedSumCtor fuel mode exclusive key fe0 fe t lps np ni s prop large cv nf cvTa=
  source_cachedBind(source_actualCachedCheckConstant fuel mode exclusive key fe cv)(\unused.
  source_cachedBind(source_cachedLift(source_unwrap SourceUnsupported SourceCtorTelescope
    (source_stripPis(np+nf)(cv_type cv))))(\cb.
  source_cachedBind(source_cachedRequire(source_structCtorResidOk t lps np nf ni(SND cb))
    SourceInvalid SourceCtorReturn)(\unused.
  source_cachedBind(source_cachedLift(source_unwrap SourceUnsupported SourceCtorTelescope
    (source_openPisAtFvars np(cv_type cv)0)))(\cq.
  source_cachedBind(source_cachedLift(source_unwrap SourceUnsupported SourceFormerTelescope
    (source_openPisAtFvars np(cv_type cvTa)0)))(\tq.
  source_cachedBind(source_actualCachedDomsAt np fuel mode fe SourceUnsupported 0
    (FST cq)(MAP source_fvarTypeD(FST tq)))(\unused.
  source_cachedBind(source_cachedLift(source_unwrap SourceUnsupported SourceCtorTelescope
    (source_openPisAtFvars nf(SND cq)np)))(\xq.
  source_cachedBind(source_cachedRequire(getAppFn(SND xq)=EConst t(MAP LParam lps) /\
    source_take np(getAppArgs(SND xq))=FST cq /\ LENGTH(getAppArgs(SND xq))=np+ni)
    SourceUnsupported SourceCtorOpenReturn)(\unused.
  source_cachedBind(source_cachedRequire(ALL(\x.source_indexedConstsResolve fe0(source_fvarTypeD x))(FST xq))
    SourceUnsupported SourceFieldResolution)(\unused.
  source_cachedBind(source_cachedRequire(ALL(source_indexedConstsResolve fe0)
    (source_drop np(getAppArgs(SND xq))))SourceInvalid SourceIndexResolution)(\unused.
  source_cachedBind(source_actualCachedFieldSorts nf fuel mode fe prop large s np(FST xq)
    (source_drop np(getAppArgs(SND xq))))(\sorts.source_cachedPure(cv,sorts))))))))))))`;;
let SOURCE_ORIGINAL_SUM_CTOR_MONOTONE = prove
 (`!mode env0 env t lps np ni s prop large cv nf cvTa.source_fuelMonotone
   (\fuel.source_checkSumCtor(source_pureKnot mode fuel)env0 env t lps np ni s prop large cv nf cvTa)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTOR] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE] THEN GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_DOMS_AT_MONOTONE] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_SUM_CTOR_TRACE = prove
 (`!fuel mode exclusive key fe0 fe t lps np ni s prop large cv nf cvTa st q next.
   source_actualCachedSumCtor fuel mode exclusive key fe0 fe t lps np ni s prop large cv nf cvTa st=INR(q,next) <=>
   ?headerUnit s1 cb cq tq domainUnit s2 xq sorts.
    source_actualCachedCheckConstant fuel mode exclusive key fe cv st=INR(headerUnit,s1) /\
    source_stripPis(np+nf)(cv_type cv)=SOME cb /\ source_structCtorResidOk t lps np nf ni(SND cb) /\
    source_openPisAtFvars np(cv_type cv)0=SOME cq /\
    source_openPisAtFvars np(cv_type cvTa)0=SOME tq /\
    source_actualCachedDomsAt np fuel mode fe SourceUnsupported 0(FST cq)(MAP source_fvarTypeD(FST tq))s1=
     INR(domainUnit,s2) /\
    source_openPisAtFvars nf(SND cq)np=SOME xq /\
    getAppFn(SND xq)=EConst t(MAP LParam lps) /\ source_take np(getAppArgs(SND xq))=FST cq /\
    LENGTH(getAppArgs(SND xq))=np+ni /\
    ALL(\x.source_indexedConstsResolve fe0(source_fvarTypeD x))(FST xq) /\
    ALL(source_indexedConstsResolve fe0)(source_drop np(getAppArgs(SND xq))) /\
    source_actualCachedFieldSorts nf fuel mode fe prop large s np(FST xq)
     (source_drop np(getAppArgs(SND xq)))s2=INR(sorts,next) /\ q=(cv,sorts)`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_CTOR;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
   SOURCE_UNWRAP_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_SUM_CTOR_SIMULATION = prove
 (`!fuel mode env0 env exclusive key fe0 fe t lps np ni s prop large cv nf cvTa st q next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe0 name=Env_find env0 name) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame 0(cv_type cvTa) /\ source_cachedOK mode env st /\
   source_actualCachedSumCtor fuel mode exclusive key fe0 fe t lps np ni s prop large cv nf cvTa st=INR(q,next) ==>
   source_cachedOK mode env next /\ source_frame 0(cv_type cv) /\ FST q=cv /\ LENGTH(SND q)=nf /\
   source_fuelRuns(\f.source_checkSumCtor(source_pureKnot mode f)env0 env t lps np ni s prop large cv nf cvTa)q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_CTOR_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame 0(cv_type cv) /\
   source_fuelRuns(\f.source_checkConstantVal(source_pureKnot mode f)env cv)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames 0(MAP source_fvarTypeD(FST cq)) /\
   source_rawFieldFrames 0(MAP source_fvarTypeD(FST tq)) /\ source_frame np(SND cq)`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES;PAIR;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_fuelRuns
   (\f.source_checkDomsAt(source_pureKnot mode f)env SourceUnsupported 0(FST cq)(MAP source_fvarTypeD(FST tq))np)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames np(MAP source_fvarTypeD(FST xq))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ LENGTH sorts=nf /\ source_fuelRuns
   (\f.source_checkStructFieldSortsI(source_pureKnot mode f)env prop large s np(FST xq)
     (source_drop np(getAppArgs(SND xq)))nf)sorts`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_FIELD_SORTS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\x.source_constsResolve env0(source_fvarTypeD x))(FST xq) /\
   ALL(source_constsResolve env0)(source_drop np(getAppArgs(SND xq)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_INDEXED_CONSTS_RESOLVE_EQ];ALL_TAC] THEN
  ASM_REWRITE_TAC[FST;SND] THEN
  SUBGOAL_THEN `?f.source_checkConstantVal(source_pureKnot mode f)env cv=INR T /\
   source_checkDomsAt(source_pureKnot mode f)env SourceUnsupported 0(FST cq)(MAP source_fvarTypeD(FST tq))np=INR T /\
   source_checkStructFieldSortsI(source_pureKnot mode f)env prop large s np(FST xq)
     (source_drop np(getAppArgs(SND xq)))nf=INR sorts` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_ORIGINAL_DOMS_AT_MONOTONE;
     SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_SUM_CTOR;SOURCE_BIND_SUCCESS;
     SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_SUM_CTORS = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe0 fe rootName lps np ni s prop large cvTa.
   source_actualCachedSumCtors [] fuel mode exclusive key fe0 fe rootName lps np ni s prop large cvTa=
    source_cachedPure([],[])) /\
  (!c cs fuel mode exclusive key fe0 fe rootName lps np ni s prop large cvTa.
   source_actualCachedSumCtors(CONS c cs)fuel mode exclusive key fe0 fe rootName lps np ni s prop large cvTa=
   source_cachedBind(source_actualCachedSumCtor fuel mode exclusive key fe0 fe rootName lps np ni s prop large
    (FST c)(SND c)cvTa)(\q.
   source_cachedBind(source_actualCachedSumCtors cs fuel mode exclusive key fe0 fe rootName lps np ni s prop large cvTa)(\qs.
    source_cachedPure(CONS(FST q,SND c)(FST qs),CONS(SND q)(SND qs)))))`;;
let SOURCE_ORIGINAL_SUM_CTORS_MONOTONE = prove
 (`!cs mode env0 env rootName lps np ni s prop large cvTa.source_fuelMonotone
   (\f.source_checkSumCtors(source_pureKnot mode f)env0 env rootName lps np ni s prop large cvTa cs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_SUM_CTORS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_SUM_CTOR_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_SUM_CTORS_SIMULATION = prove
 (`!cs fuel mode env0 env exclusive key fe0 fe rootName lps np ni s prop large cvTa st qs next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe0 name=Env_find env0 name) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame 0(cv_type cvTa) /\ source_cachedOK mode env st /\
   source_actualCachedSumCtors cs fuel mode exclusive key fe0 fe rootName lps np ni s prop large cvTa st=INR(qs,next) ==>
   source_cachedOK mode env next /\ FST qs=cs /\ ALL(\c.source_frame 0(cv_type(FST c)))cs /\
   source_fuelRuns(\f.source_checkSumCtors(source_pureKnot mode f)env0 env rootName lps np ni s prop large cvTa cs)qs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_CTORS;SOURCE_CACHED_PURE_RUN;SOURCE_CHECK_SUM_CTORS;
     SOURCE_FUEL_RUNS_PURE;ALL;FST] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q rest middle.
   source_actualCachedSumCtor fuel mode exclusive key fe0 fe rootName lps np ni s prop large(FST h)(SND h)cvTa st=
    INR(q,middle) /\
   source_actualCachedSumCtors t fuel mode exclusive key fe0 fe rootName lps np ni s prop large cvTa middle=
    INR(rest,next) /\ qs=(CONS(FST q,SND h)(FST rest),CONS(SND q)(SND rest))`
   (X_CHOOSE_THEN `q:constant_val#klevel list`
    (X_CHOOSE_THEN `rest:(constant_val#num)list#(klevel list)list`
     (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_CTORS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ FST q=FST h /\ source_frame 0(cv_type(FST h)) /\
   source_fuelRuns(\f.source_checkSumCtor(source_pureKnot mode f)env0 env rootName lps np ni s prop large(FST h)(SND h)cvTa)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_CTOR_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ FST rest=t /\ ALL(\c.source_frame 0(cv_type(FST c)))t /\
   source_fuelRuns(\f.source_checkSumCtors(source_pureKnot mode f)env0 env rootName lps np ni s prop large cvTa t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[FST;SND;ALL;PAIR] THEN
  SUBGOAL_THEN `?f.
   source_checkSumCtor(source_pureKnot mode f)env0 env rootName lps np ni s prop large(FST h)(SND h)cvTa=INR q /\
   source_checkSumCtors(source_pureKnot mode f)env0 env rootName lps np ni s prop large cvTa t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_SUM_CTOR_MONOTONE;SOURCE_ORIGINAL_SUM_CTORS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CTORS = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe0 fe p.source_actualCachedBlockCtors [] fuel mode exclusive key fe0 fe p=
   source_cachedPure([],[])) /\
  (!m rest fuel mode exclusive key fe0 fe p.source_actualCachedBlockCtors(CONS m rest)fuel mode exclusive key fe0 fe p=
   source_cachedBind(source_actualCachedSumCtors(source_ms_ctors(FST m))fuel mode exclusive key fe0 fe
    (cv_name(source_ms_cvT(FST m)))(source_blockLps p)(source_bs_nP p)(source_ms_nIdx(FST m))
    (source_bs_resSort p)(source_bs_isProp p)(source_bs_large p)(SND m))(\q.
   source_cachedBind(source_actualCachedBlockCtors rest fuel mode exclusive key fe0 fe p)(\qs.
    source_cachedPure(CONS(FST q)(FST qs),CONS(SND q)(SND qs)))))`;;
let SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE = prove
 (`!members mode env0 env p.source_fuelMonotone
   (\f.source_checkBlockCtors(source_pureKnot mode f)env0 env p members)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_SUM_CTORS_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CTORS_SIMULATION = prove
 (`!members fuel mode env0 env exclusive key fe0 fe p st qs next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe0 name=Env_find env0 name) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\m.source_frame 0(cv_type(SND m)))members /\ source_cachedOK mode env st /\
   source_actualCachedBlockCtors members fuel mode exclusive key fe0 fe p st=INR(qs,next) ==>
   source_cachedOK mode env next /\ FST qs=MAP(\m.source_ms_ctors(FST m))members /\
   ALL(ALL(\c.source_frame 0(cv_type(FST c))))(FST qs) /\
   source_fuelRuns(\f.source_checkBlockCtors(source_pureKnot mode f)env0 env p members)qs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTORS;SOURCE_CACHED_PURE_RUN;SOURCE_CHECK_BLOCK_CTORS;
     SOURCE_FUEL_RUNS_PURE;ALL;MAP;FST] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q rest middle.
   source_actualCachedSumCtors(source_ms_ctors(FST h))fuel mode exclusive key fe0 fe
    (cv_name(source_ms_cvT(FST h)))(source_blockLps p)(source_bs_nP p)(source_ms_nIdx(FST h))
    (source_bs_resSort p)(source_bs_isProp p)(source_bs_large p)(SND h)st=INR(q,middle) /\
   source_actualCachedBlockCtors t fuel mode exclusive key fe0 fe p middle=INR(rest,next) /\
   qs=(CONS(FST q)(FST rest),CONS(SND q)(SND rest))`
   (X_CHOOSE_THEN `q:(constant_val#num)list#(klevel list)list`
    (X_CHOOSE_THEN `rest:((constant_val#num)list)list#((klevel list)list)list`
     (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTORS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ FST q=source_ms_ctors(FST h) /\
   ALL(\c.source_frame 0(cv_type(FST c)))(source_ms_ctors(FST h)) /\
   source_fuelRuns(\f.source_checkSumCtors(source_pureKnot mode f)env0 env(cv_name(source_ms_cvT(FST h)))
    (source_blockLps p)(source_bs_nP p)(source_ms_nIdx(FST h))(source_bs_resSort p)(source_bs_isProp p)
    (source_bs_large p)(SND h)(source_ms_ctors(FST h)))q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_CTORS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ FST rest=MAP(\m.source_ms_ctors(FST m))t /\
   ALL(ALL(\c.source_frame 0(cv_type(FST c))))(FST rest) /\
   source_fuelRuns(\f.source_checkBlockCtors(source_pureKnot mode f)env0 env p t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP;ALL;FST;SND] THEN
  SUBGOAL_THEN `?f.
   source_checkSumCtors(source_pureKnot mode f)env0 env(cv_name(source_ms_cvT(FST h)))
    (source_blockLps p)(source_bs_nP p)(source_ms_nIdx(FST h))(source_bs_resSort p)(source_bs_isProp p)
    (source_bs_large p)(SND h)(source_ms_ctors(FST h))=INR q /\
   source_checkBlockCtors(source_pureKnot mode f)env0 env p t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_SUM_CTORS_MONOTONE;SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_constructor_theorems=[
 "SOURCE_ORIGINAL_SUM_CTOR_MONOTONE",SOURCE_ORIGINAL_SUM_CTOR_MONOTONE;
 "SOURCE_ACTUAL_CACHED_SUM_CTOR_TRACE",SOURCE_ACTUAL_CACHED_SUM_CTOR_TRACE;
 "SOURCE_ACTUAL_CACHED_SUM_CTOR_SIMULATION",SOURCE_ACTUAL_CACHED_SUM_CTOR_SIMULATION;
 "SOURCE_ORIGINAL_SUM_CTORS_MONOTONE",SOURCE_ORIGINAL_SUM_CTORS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_SUM_CTORS_SIMULATION",SOURCE_ACTUAL_CACHED_SUM_CTORS_SIMULATION;
 "SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE",SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_CTORS_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_CTORS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED CONSTRUCTOR VERIFIED] %s\n%!" name)source_actual_cached_constructor_theorems;;
