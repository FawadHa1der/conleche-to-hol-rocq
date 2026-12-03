(* The class matcher restores guarded parameter variables, abstracts
   actual former names, and keeps both inference calls before equality.
   Failed boolean comparisons are successful monadic answers too. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_call_composition;;
open Source_cached_comparison_lists;;
open Source_cached_bulk_step_joins;;
open Source_cached_memo_lanes;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_target_params;;
open Source_target_abs_bindings;;
open Source_nest_context;;
open Source_table_flatten;;
open Source_seed_argument_frames;;
open Source_hole_binding_scope;;
open Source_nat_reduction;;
open Source_constants;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
let SOURCE_TARGET_ABS_FRAME_PARTS = prove
 (`!e d names us holes.
   ALL(\h.source_wscoped d h /\ source_leavesBounded h)holes /\
   source_wscoped d e /\ source_leavesBounded e ==>
   source_wscoped d(source_targetAbs names us holes e) /\
   source_leavesBounded(source_targetAbs names us holes e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_ABS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_TARGET_ABS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_TARGET_ABS] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`name:kname`;`ls:klevel list`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS] THEN COND_CASES_TAC THENL
     [ALL_TAC;ASM_REWRITE_TAC[]] THEN
    STRUCT_CASES_TAC(ISPEC `source_findIndex(name:kname)names`(cases "option")) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_GET_DEFAULT_PROPERTY THEN
    ASM_REWRITE_TAC[SOURCE_WSCOPED;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_WSCOPED;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM_APPEND] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_WSCOPED;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM_APPEND] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_WSCOPED;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM_APPEND] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_WSCOPED;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM_APPEND] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_TARGET_ABS] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_WSCOPED;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES] THEN ASM_MESON_TAC[]]);;
let SOURCE_TARGET_ABS_FRAME = prove
 (`!d names us holes e.ALL(source_frame d)holes /\ source_frame d e ==>
   source_frame d(source_targetAbs names us holes e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\h.source_bvarBound h=0)holes /\
   ALL(\h.source_wscoped d h /\ source_leavesBounded h)holes` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_TARGET_ABS_FRAME_PARTS;SOURCE_TARGET_ABS_BOUND;SOURCE_FRAME]);;
let SOURCE_TARGET_HOLES_FRAME = prove
 (`!tys base.ALL(source_frame 0)tys ==>
   ALL(source_frame(base+LENGTH tys))(source_targetHoles tys base)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_TARGET_HOLES;ALL_MAP;GSYM ALL_MEM;o_DEF;SOURCE_INDEX_RANGE_MEM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame 0(source_getDefault tys i(EBVar 0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(base+i)(source_getDefault tys i(EBVar 0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MONO;LE_0];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;
   SOURCE_FVARLEAVES;MEM;PAIR_EQ] THEN
  ASM_MESON_TAC[SOURCE_FRAME;SOURCE_LEAVES_BOUNDED;ARITH_RULE `i<n ==> base+i<base+n`]);;
let SOURCE_ACTUAL_CACHED_TARGET_PAIR = new_definition
 `source_actualCachedTargetPair fuel mode fe d a b=
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d a)(\unused.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d b)(\unused.
    source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)d a b))`;;
let SOURCE_ORIGINAL_TARGET_PAIR_MONOTONE = prove
 (`!mode env d a b.source_fuelMonotone(\f.
   source_bind(source_call_infer(source_pureKnot mode f)env d a)(\unused.
   source_bind(source_call_infer(source_pureKnot mode f)env d b)(\unused.
    source_call_defeq(source_pureKnot mode f)env d a b)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_TARGET_PAIR_SIMULATION = prove
 (`!fuel mode env fe d a b st ok next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d a /\ source_frame d b /\ source_cachedOK mode env st /\
   source_actualCachedTargetPair fuel mode fe d a b st=INR(ok,next) ==>
   source_cachedOK mode env next /\ source_fuelRuns(\f.
    source_bind(source_call_infer(source_pureKnot mode f)env d a)(\unused.
    source_bind(source_call_infer(source_pureKnot mode f)env d b)(\unused.
     source_call_defeq(source_pureKnot mode f)env d a b)))ok`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_TARGET_PAIR;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ta s1 tb s2.
   source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d a st=INR(ta,s1) /\
   source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d b s1=INR(tb,s2) /\
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)d a b s2=INR(ok,next)`
   (X_CHOOSE_THEN `ta:kexpr`(X_CHOOSE_THEN `s1:source_cached_state`
    (X_CHOOSE_THEN `tb:kexpr`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d a)ta`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d b)tb`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_call_defeq(source_pureKnot mode f)env d a b)ok`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_call_infer(source_pureKnot mode f)env d a=INR ta /\
   source_call_infer(source_pureKnot mode f)env d b=INR tb /\
   source_call_defeq(source_pureKnot mode f)env d a b=INR ok` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;
     SOURCE_CACHED_UNARY_PURE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_TARGET_PARAMS = new_recursive_definition list_RECURSION
 `(!fuel mode fe d absM pfvs ys.
   source_actualCachedTargetParams [] fuel mode fe d absM pfvs ys=source_cachedPure(ys=[])) /\
  (!a xs fuel mode fe d absM pfvs ys.
   source_actualCachedTargetParams(CONS a xs)fuel mode fe d absM pfvs ys=
   match ys with [] -> source_cachedPure F | CONS b rest ->
    if source_bvarBound a=0 /\ source_bvarBound b=0 /\
      source_fvarRange a<=LENGTH pfvs /\ source_fvarRange b<=LENGTH pfvs then
     let a'=absM(source_targetCanonParams pfvs a) in let b'=absM(source_targetCanonParams pfvs b) in
     if a'=b' then source_actualCachedTargetParams xs fuel mode fe d absM pfvs rest else
      source_cachedBind(source_actualCachedTargetPair fuel mode fe d a' b')(\ok.
       if ok then source_actualCachedTargetParams xs fuel mode fe d absM pfvs rest else source_cachedPure F)
    else source_cachedPure F)`;;
let SOURCE_ORIGINAL_TARGET_PARAMS_MONOTONE = prove
 (`!xs mode env d absM pfvs ys.source_fuelMonotone
   (\f.source_targetParamsDefEq(source_pureKnot mode f)env d absM pfvs xs ys)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ;SOURCE_FUEL_MONOTONE_PURE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_FUEL_MONOTONE_PURE]) THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_TARGET_PARAMS_SIMULATION = prove
 (`!xs fuel mode env fe d absM pfvs ys st ok next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   (!e.source_frame d e ==> source_frame d(absM e)) /\ ALL(source_frame d)pfvs /\
   source_cachedOK mode env st /\
   source_actualCachedTargetParams xs fuel mode fe d absM pfvs ys st=INR(ok,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_targetParamsDefEq(source_pureKnot mode f)env d absM pfvs xs ys)ok`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_TARGET_PARAMS;SOURCE_CACHED_PURE_RUN;
     SOURCE_TARGET_PARAMS_DEFEQ;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_TARGET_PARAMS;SOURCE_CACHED_PURE_RUN;
     SOURCE_TARGET_PARAMS_DEFEQ;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `source_bvarBound h=0 /\ source_bvarBound h'=0 /\
   source_fvarRange h<=LENGTH(pfvs:kexpr list) /\ source_fvarRange h'<=LENGTH pfvs` THENL
   [ALL_TAC;
    ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_PARAMS;SOURCE_CACHED_PURE_RUN;
     SOURCE_TARGET_PARAMS_DEFEQ;SOURCE_FUEL_RUNS_PURE]] THEN
  SUBGOAL_THEN `source_frame d(absM(source_targetCanonParams pfvs h)) /\
   source_frame d(absM(source_targetCanonParams pfvs h'))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESTORE_BINDINGS_FRAME;SOURCE_TARGET_CANON_PARAMS];ALL_TAC] THEN
  ASM_CASES_TAC `(absM:kexpr->kexpr)(source_targetCanonParams pfvs h)=absM(source_targetCanonParams pfvs h')` THENL
   [UNDISCH_TAC `source_actualCachedTargetParams(CONS h t)fuel mode fe d absM pfvs(CONS h' t')st=INR(ok,next)` THEN
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_TARGET_PARAMS;LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\f.source_targetParamsDefEq(source_pureKnot mode f)env d absM pfvs t t')ok`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  SUBGOAL_THEN `?equal middle.source_actualCachedTargetPair fuel mode fe d
    (absM(source_targetCanonParams pfvs h))(absM(source_targetCanonParams pfvs h'))st=INR(equal,middle) /\
   (if equal then source_actualCachedTargetParams t fuel mode fe d absM pfvs t' else source_cachedPure F)middle=INR(ok,next)`
   (X_CHOOSE_THEN `equal:bool`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_PARAMS;LET_DEF;LET_END_DEF;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns(\f.
   source_bind(source_call_infer(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h)))(\unused.
   source_bind(source_call_infer(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h')))(\unused.
    source_call_defeq(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h))
     (absM(source_targetCanonParams pfvs h')))))equal`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_PAIR_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `equal:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\f.source_targetParamsDefEq(source_pureKnot mode f)env d absM pfvs t t')ok`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?f.
     source_bind(source_call_infer(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h)))(\unused.
     source_bind(source_call_infer(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h')))(\unused.
      source_call_defeq(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h))
       (absM(source_targetCanonParams pfvs h'))))=INR T /\
     source_targetParamsDefEq(source_pureKnot mode f)env d absM pfvs t t'=INR ok` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_REWRITE_TAC[SOURCE_ORIGINAL_TARGET_PAIR_MONOTONE;SOURCE_ORIGINAL_TARGET_PARAMS_MONOTONE];
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_TARGET_PARAMS_DEFEQ;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]];
    SUBGOAL_THEN `ok=F /\ next=middle` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_fuelRuns(\f.
     source_bind(source_call_infer(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h)))(\unused.
     source_bind(source_call_infer(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h')))(\unused.
      source_call_defeq(source_pureKnot mode f)env d(absM(source_targetCanonParams pfvs h))
       (absM(source_targetCanonParams pfvs h')))))equal` THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_TARGET_PARAMS_DEFEQ;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH = new_definition
 `source_actualCachedTargetClassMatch fuel mode fe p formerTys pfvs us ds lvls eds=
   if uc_equivList us lvls=SOME T then
    source_actualCachedTargetParams ds fuel mode fe(LENGTH pfvs+LENGTH formerTys)
     (source_targetAbs(source_memberNames p)(MAP LParam(source_blockLps p))
      (source_targetHoles formerTys(LENGTH pfvs)))pfvs eds
   else source_cachedPure F`;;
let SOURCE_ORIGINAL_TARGET_CLASS_MATCH_MONOTONE = prove
 (`!mode env p formerTys pfvs us ds lvls eds.source_fuelMonotone
   (\f.source_targetClassMatch(source_pureKnot mode f)env p formerTys pfvs us ds lvls eds)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_CLASS_MATCH] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_TARGET_PARAMS_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH_SIMULATION = prove
 (`!fuel mode env fe p formerTys pfvs us ds lvls eds st ok next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)formerTys /\ ALL(source_frame(LENGTH pfvs))pfvs /\
   source_cachedOK mode env st /\
   source_actualCachedTargetClassMatch fuel mode fe p formerTys pfvs us ds lvls eds st=INR(ok,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_targetClassMatch(source_pureKnot mode f)env p formerTys pfvs us ds lvls eds)ok`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `uc_equivList us lvls=SOME T` THENL
   [ALL_TAC;ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH;SOURCE_CACHED_PURE_RUN;
     SOURCE_TARGET_CLASS_MATCH;SOURCE_FUEL_RUNS_PURE]] THEN
  SUBGOAL_THEN `ALL(source_frame(LENGTH(pfvs:kexpr list)+LENGTH(formerTys:kexpr list)))pfvs /\
   ALL(source_frame(LENGTH pfvs+LENGTH formerTys))(source_targetHoles formerTys(LENGTH pfvs))`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_HOLES_FRAME;SOURCE_FRAME_MONO;LE_ADD;ALL_MEM];ALL_TAC] THEN
  UNDISCH_TAC `source_actualCachedTargetClassMatch fuel mode fe p formerTys pfvs us ds lvls eds st=INR(ok,next)` THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CLASS_MATCH] THEN
  MATCH_MP_TAC SOURCE_ACTUAL_CACHED_TARGET_PARAMS_SIMULATION THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`fe:source_indexed_env`;`st:source_cached_state`] THEN
  ASM_MESON_TAC[SOURCE_TARGET_ABS_FRAME]);;
let source_actual_cached_target_params_theorems=[
 "SOURCE_TARGET_ABS_FRAME_PARTS",SOURCE_TARGET_ABS_FRAME_PARTS;
 "SOURCE_TARGET_ABS_FRAME",SOURCE_TARGET_ABS_FRAME;
 "SOURCE_TARGET_HOLES_FRAME",SOURCE_TARGET_HOLES_FRAME;
 "SOURCE_ORIGINAL_TARGET_PAIR_MONOTONE",SOURCE_ORIGINAL_TARGET_PAIR_MONOTONE;
 "SOURCE_ACTUAL_CACHED_TARGET_PAIR_SIMULATION",SOURCE_ACTUAL_CACHED_TARGET_PAIR_SIMULATION;
 "SOURCE_ORIGINAL_TARGET_PARAMS_MONOTONE",SOURCE_ORIGINAL_TARGET_PARAMS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_TARGET_PARAMS_SIMULATION",SOURCE_ACTUAL_CACHED_TARGET_PARAMS_SIMULATION;
 "SOURCE_ORIGINAL_TARGET_CLASS_MATCH_MONOTONE",SOURCE_ORIGINAL_TARGET_CLASS_MATCH_MONOTONE;
 "SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH_SIMULATION",SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED TARGET PARAMS VERIFIED] %s\n%!" name)source_actual_cached_target_params_theorems;;
