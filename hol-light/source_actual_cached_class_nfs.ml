(* Class normalization visits the positivity table from its tail.  Class
   order is forward, and only the selected normal-form field is replaced. *)
open Con_leche;;
open Source_actual_cached_target_params;;
open Source_actual_cached_classes;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_class_targets;;
open Source_class_records;;
open Source_target_major;;
open Source_target_params;;
open Source_nest_records;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_lambda;;
let SOURCE_TARGET_MAJOR_EXACT_OPENERS = prove
 (`!env p ctors pfvs fvs ty m.
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   source_majorOpeners m=pfvs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex"
    with Failure _->false)(snd g) in STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;LET_DEF;LET_END_DEF;
    injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major`
    then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJOROPENERS]);;
let SOURCE_CLASS_MAJORS_EXACT_OPENERS = prove
 (`!keys r env p ctors params ms.
   source_classMajors r env p ctors params keys=INR ms ==>
   ALL(\m.source_majorOpeners m=params)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_EXACT_OPENERS]);;
let SOURCE_BLOCK_CLASSES_EXACT_OPENERS = prove
 (`!r env p params ctors rd ms.
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m.source_majorOpeners m=params)ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_EXACT_OPENERS]);;
let SOURCE_CLASSES_NFS_EXACT_OPENERS = prove
 (`!ms r env p tys tbl out params.
   ALL(\m.source_majorOpeners m=params)ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m.source_majorOpeners m=params)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_TARGET_MAJOR_NFS = new_recursive_definition list_RECURSION
 `(!fuel mode fe p formerTys pfvs us ds ctors.
   source_actualCachedTargetMajorNfs [] fuel mode fe p formerTys pfvs us ds ctors=source_cachedPure []) /\
  (!e es fuel mode fe p formerTys pfvs us ds ctors.
   source_actualCachedTargetMajorNfs(CONS e es)fuel mode fe p formerTys pfvs us ds ctors=
   source_cachedBind(source_actualCachedTargetMajorNfs es fuel mode fe p formerTys pfvs us ds ctors)(\rest.
    if EX(\c.cv_name(FST c)=source_nfCtor e)ctors then
     source_cachedBind(source_actualCachedTargetClassMatch fuel mode fe p formerTys pfvs us ds
      (source_nfLevels e)(source_nfArgs e))(\ok.source_cachedPure(if ok then CONS e rest else rest))
    else source_cachedPure rest))`;;
let SOURCE_ORIGINAL_TARGET_MAJOR_NFS_MONOTONE = prove
 (`!es mode env p formerTys pfvs us ds ctors.source_fuelMonotone
   (\f.source_targetMajorNfs(source_pureKnot mode f)env p formerTys pfvs us ds ctors es)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_MAJOR_NFS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_NFS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_TARGET_CLASS_MATCH_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_TARGET_MAJOR_NFS_SIMULATION = prove
 (`!es fuel mode env fe p formerTys pfvs us ds ctors st out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)formerTys /\ ALL(source_frame(LENGTH pfvs))pfvs /\
   source_cachedOK mode env st /\
   source_actualCachedTargetMajorNfs es fuel mode fe p formerTys pfvs us ds ctors st=INR(out,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_targetMajorNfs(source_pureKnot mode f)env p formerTys pfvs us ds ctors es)out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_TARGET_MAJOR_NFS;SOURCE_CACHED_PURE_RUN;
     SOURCE_TARGET_MAJOR_NFS;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?rest middle.
   source_actualCachedTargetMajorNfs t fuel mode fe p formerTys pfvs us ds ctors st=INR(rest,middle) /\
   (if EX(\c.cv_name(FST c)=source_nfCtor h)ctors then
     source_cachedBind(source_actualCachedTargetClassMatch fuel mode fe p formerTys pfvs us ds
      (source_nfLevels h)(source_nfArgs h))(\ok.source_cachedPure(if ok then CONS h rest else rest))
    else source_cachedPure rest)middle=INR(out,next)`
   (X_CHOOSE_THEN `rest:source_nest_ctor_nf list`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_MAJOR_NFS;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_targetMajorNfs(source_pureKnot mode f)env p formerTys pfvs us ds ctors t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `EX(\c.cv_name(FST c)=source_nfCtor h)ctors` THENL
   [ALL_TAC;
    SUBGOAL_THEN `out=rest /\ next=middle` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_TARGET_MAJOR_NFS;SOURCE_BIND_SUCCESS]] THEN
  SUBGOAL_THEN `?ok.source_actualCachedTargetClassMatch fuel mode fe p formerTys pfvs us ds
    (source_nfLevels h)(source_nfArgs h)middle=INR(ok,next) /\
   out=(if ok then CONS h rest else rest)`
   (X_CHOOSE_THEN `ok:bool` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_targetClassMatch(source_pureKnot mode f)env p formerTys pfvs us ds
    (source_nfLevels h)(source_nfArgs h))ok` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_targetMajorNfs(source_pureKnot mode f)env p formerTys pfvs us ds ctors t=INR rest /\
   source_targetClassMatch(source_pureKnot mode f)env p formerTys pfvs us ds
    (source_nfLevels h)(source_nfArgs h)=INR ok` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_TARGET_MAJOR_NFS_MONOTONE;SOURCE_ORIGINAL_TARGET_CLASS_MATCH_MONOTONE];
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_TARGET_MAJOR_NFS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_CLASSES_NFS = new_recursive_definition list_RECURSION
 `(!fuel mode fe p formerTys tbl.
   source_actualCachedClassesNfs [] fuel mode fe p formerTys tbl=source_cachedPure []) /\
  (!m ms fuel mode fe p formerTys tbl.
   source_actualCachedClassesNfs(CONS m ms)fuel mode fe p formerTys tbl=
   source_cachedBind(source_actualCachedTargetMajorNfs tbl fuel mode fe p formerTys
    (source_majorOpeners m)(source_majorLevels m)(source_majorArgs m)(source_majorCtors m))(\es.
   source_cachedBind(source_actualCachedClassesNfs ms fuel mode fe p formerTys tbl)
    (\rest.source_cachedPure(CONS(source_majorWithNfs m es)rest))))`;;
let SOURCE_ORIGINAL_CLASSES_NFS_MONOTONE = prove
 (`!ms mode env p formerTys tbl.source_fuelMonotone
   (\f.source_classesNfs(source_pureKnot mode f)env p formerTys tbl ms)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASSES_NFS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_TARGET_MAJOR_NFS_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASSES_NFS_SIMULATION = prove
 (`!ms fuel mode env fe p formerTys tbl st out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)formerTys /\
   ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms /\
   source_cachedOK mode env st /\
   source_actualCachedClassesNfs ms fuel mode fe p formerTys tbl st=INR(out,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classesNfs(source_pureKnot mode f)env p formerTys tbl ms)out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASSES_NFS;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASSES_NFS;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?es middle rest.
   source_actualCachedTargetMajorNfs tbl fuel mode fe p formerTys
    (source_majorOpeners h)(source_majorLevels h)(source_majorArgs h)(source_majorCtors h)st=INR(es,middle) /\
   source_actualCachedClassesNfs t fuel mode fe p formerTys tbl middle=INR(rest,next) /\
   out=CONS(source_majorWithNfs h es)rest`
   (X_CHOOSE_THEN `es:source_nest_ctor_nf list`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `rest:source_target_major list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASSES_NFS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_targetMajorNfs(source_pureKnot mode f)env p formerTys
    (source_majorOpeners h)(source_majorLevels h)(source_majorArgs h)(source_majorCtors h)tbl)es`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_MAJOR_NFS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classesNfs(source_pureKnot mode f)env p formerTys tbl t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_targetMajorNfs(source_pureKnot mode f)env p formerTys
    (source_majorOpeners h)(source_majorLevels h)(source_majorArgs h)(source_majorCtors h)tbl=INR es /\
   source_classesNfs(source_pureKnot mode f)env p formerTys tbl t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_TARGET_MAJOR_NFS_MONOTONE;SOURCE_ORIGINAL_CLASSES_NFS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_NFS_SIMULATION = prove
 (`!fuel mode env fe p params ctors formerTys tbl st rd ms middle out next.
   env=source_flattenEnv(source_indexedEnv fe) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   LENGTH params=source_bs_nP p /\ ALL(source_frame(source_bs_nP p))params /\
   ALL(source_frame 0)formerTys /\ source_cachedOK mode env st /\
   source_actualCachedCheckBlockClasses fuel mode fe p params ctors st=INR((rd,ms),middle) /\
   source_actualCachedClassesNfs ms fuel mode fe p formerTys tbl middle=INR(out,next) ==>
   source_cachedOK mode env next /\ ALL(\m.source_majorOpeners m=params)out /\
   ?f.source_checkBlockClasses(source_pureKnot mode f)env p params ctors=INR(rd,ms) /\
    source_classesNfs(source_pureKnot mode f)env p formerTys tbl ms=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_checkBlockClasses(source_pureKnot mode f)env p params ctors)(rd,ms)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m.source_majorOpeners m=params)ms` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BLOCK_CLASSES_EXACT_OPENERS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms`
   ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classesNfs(source_pureKnot mode f)env p formerTys tbl ms)out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASSES_NFS_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASSES_NFS_EXACT_OPENERS];
    MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE;SOURCE_ORIGINAL_CLASSES_NFS_MONOTONE]]);;
let source_actual_cached_class_nfs_theorems=[
 "SOURCE_TARGET_MAJOR_EXACT_OPENERS",SOURCE_TARGET_MAJOR_EXACT_OPENERS;
 "SOURCE_CLASS_MAJORS_EXACT_OPENERS",SOURCE_CLASS_MAJORS_EXACT_OPENERS;
 "SOURCE_BLOCK_CLASSES_EXACT_OPENERS",SOURCE_BLOCK_CLASSES_EXACT_OPENERS;
 "SOURCE_CLASSES_NFS_EXACT_OPENERS",SOURCE_CLASSES_NFS_EXACT_OPENERS;
 "SOURCE_ORIGINAL_TARGET_MAJOR_NFS_MONOTONE",SOURCE_ORIGINAL_TARGET_MAJOR_NFS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_TARGET_MAJOR_NFS_SIMULATION",SOURCE_ACTUAL_CACHED_TARGET_MAJOR_NFS_SIMULATION;
 "SOURCE_ORIGINAL_CLASSES_NFS_MONOTONE",SOURCE_ORIGINAL_CLASSES_NFS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASSES_NFS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASSES_NFS_SIMULATION;
 "SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_NFS_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_NFS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED CLASS NFS VERIFIED] %s\n%!" name)source_actual_cached_class_nfs_theorems;;
