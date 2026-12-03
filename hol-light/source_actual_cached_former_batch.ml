(* Actual former-list execution and positional parameter agreement. The
   descending comparison loop and the level comparison keep the source
   order; their original common fuel is derived from executed calls. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_block_former;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_cached_comparison_lists;;
open Source_fuel_run_composition;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_block_formers;;
open Source_field_frames;;
open Source_open_field_frames;;
open Source_prefix_weakening;;
open Source_declaration_checks;;
open Source_inference;;
open Source_quick;;
open Source_lambda;;
let SOURCE_FUEL_MONOTONE_CONSTANT = prove
 (`!result:source_error+A. source_fuelMonotone(\fuel:num. result)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[]);;
let source_actual_constant_fuel_bind_tac : tactic =
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FUEL_MONOTONE_CONSTANT];GEN_TAC];;
let SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE = prove
 (`!mode env np ms.source_fuelMonotone
   (\fuel.source_checkBlockTele(source_pureKnot mode fuel)env np ms)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_SUM_TELE_MONOTONE] THEN GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TELES = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe np.source_actualCachedBlockTeles [] fuel mode exclusive key fe np=
    source_cachedPure []) /\
  (!ms rest fuel mode exclusive key fe np.
   source_actualCachedBlockTeles(CONS ms rest)fuel mode exclusive key fe np=
   source_cachedBind(source_actualCachedBlockTele fuel mode exclusive key fe np ms)(\q.
   source_cachedBind(source_actualCachedBlockTeles rest fuel mode exclusive key fe np)(\qs.
    source_cachedPure(CONS q qs))))`;;
let SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE = prove
 (`!members mode env np.source_fuelMonotone
   (\fuel.source_checkBlockTeles(source_pureKnot mode fuel)env np members)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TELES_SIMULATION = prove
 (`!members fuel mode env exclusive key fe np st qs next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\
   source_actualCachedBlockTeles members fuel mode exclusive key fe np st=INR(qs,next) ==>
   source_cachedOK mode env next /\ ALL(\q.source_frame 0(cv_type(FST q)))qs /\
   source_fuelRuns(\f.source_checkBlockTeles(source_pureKnot mode f)env np members)qs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_PURE_RUN;
     SOURCE_CHECK_BLOCK_TELES;SOURCE_FUEL_RUNS_PURE;ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q rest middle.
   source_actualCachedBlockTele fuel mode exclusive key fe np h st=INR(q,middle) /\
   source_actualCachedBlockTeles t fuel mode exclusive key fe np middle=INR(rest,next) /\ qs=CONS q rest`
   (X_CHOOSE_THEN `q:constant_val#klevel`(X_CHOOSE_THEN `rest:(constant_val#klevel)list`
    (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame 0(cv_type(FST q)) /\
   source_fuelRuns(\f.source_checkBlockTele(source_pureKnot mode f)env np h)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ ALL(\q.source_frame 0(cv_type(FST q)))rest /\
   source_fuelRuns(\f.source_checkBlockTeles(source_pureKnot mode f)env np t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL] THEN
  SUBGOAL_THEN `?f.source_checkBlockTele(source_pureKnot mode f)env np h=INR q /\
   source_checkBlockTeles(source_pureKnot mode f)env np t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE;SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_DOMS_AT = new_recursive_definition num_RECURSION
 `(!fuel mode fe kind off fvs doms.source_actualCachedDomsAt 0 fuel mode fe kind off fvs doms=
    source_cachedPure T) /\
  (!j fuel mode fe kind off fvs doms.source_actualCachedDomsAt(SUC j)fuel mode fe kind off fvs doms=
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceDomainIndex(source_nthOption fvs j)))(\a.
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceDomainIndex(source_nthOption doms j)))(\b.
   source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)(off+j)(source_fvarTypeD a)b)(\ok.
   source_cachedBind(source_cachedRequire ok kind SourceParameterMismatch)(\unused.
    source_actualCachedDomsAt j fuel mode fe kind off fvs doms)))))`;;
let SOURCE_ORIGINAL_DOMS_AT_MONOTONE = prove
 (`!n mode env kind off fvs doms.source_fuelMonotone
   (\fuel.source_checkDomsAt(source_pureKnot mode fuel)env kind off fvs doms n)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_DOMS_AT;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_DOMS_AT] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION = prove
 (`!n fuel mode env fe kind off fvs doms st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_rawFieldFrames off(MAP source_fvarTypeD fvs) /\ source_rawFieldFrames off doms /\
   source_cachedOK mode env st /\
   source_actualCachedDomsAt n fuel mode fe kind off fvs doms st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\ source_fuelRuns
    (\f.source_checkDomsAt(source_pureKnot mode f)env kind off fvs doms n)T`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT;SOURCE_CACHED_PURE_RUN;
      SOURCE_CHECK_DOMS_AT;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a b middle.source_nthOption fvs n=SOME a /\ source_nthOption doms n=SOME b /\
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)(off+n)(source_fvarTypeD a)b st=INR(T,middle) /\
   source_actualCachedDomsAt n fuel mode fe kind off fvs doms middle=INR(unit,next)`
   (X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `b:kexpr`
    (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_CACHED_REQUIRE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(off+n)(source_fvarTypeD a) /\ source_frame(off+n)b`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RAW_FIELD_FRAME_ENTRY;SOURCE_NTH_OPTION_RUN;LENGTH_MAP;EL_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_call_defeq(source_pureKnot mode f)env(off+n)(source_fvarTypeD a)b)T`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode env next /\ source_fuelRuns
   (\f.source_checkDomsAt(source_pureKnot mode f)env kind off fvs doms n)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_call_defeq(source_pureKnot mode f)env(off+n)(source_fvarTypeD a)b=INR T /\
   source_checkDomsAt(source_pureKnot mode f)env kind off fvs doms n=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_ORIGINAL_DOMS_AT_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_DOMS_AT;SOURCE_BIND_SUCCESS;
     SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_AGREE = new_recursive_definition list_RECURSION
 `(!fuel mode fe np cv0 s0.source_actualCachedBlockAgree [] fuel mode fe np cv0 s0=source_cachedPure T) /\
  (!q rest fuel mode fe np cv0 s0.source_actualCachedBlockAgree(CONS q rest)fuel mode fe np cv0 s0=
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceFormerTelescope
     (source_openPisAtFvars np(cv_type cv0)0)))(\tq0.
   source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceParameterMismatch
     (source_openPisAtFvars np(cv_type(FST q))0)))(\tq.
   source_cachedBind(source_cachedRequire(LENGTH(FST tq)=LENGTH(FST tq0))SourceInvalid SourceParameterMismatch)(\unused.
   source_cachedBind(source_actualCachedDomsAt np fuel mode fe SourceInvalid 0
     (FST tq)(MAP source_fvarTypeD(FST tq0)))(\unused.
   source_cachedBind(source_cachedLift(source_liftFueled SourceUniverseMismatch(uc_equiv(SND q)s0)))(\eq.
   source_cachedBind(source_cachedRequire eq SourceInvalid SourceUniverseMismatch)(\unused.
    source_actualCachedBlockAgree rest fuel mode fe np cv0 s0)))))))`;;
let SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE = prove
 (`!qs mode env np cv0 s0.source_fuelMonotone
   (\fuel.source_checkBlockAgree(source_pureKnot mode fuel)env np cv0 s0 qs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_DOMS_AT_MONOTONE] THEN GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_CACHED_BLOCK_AGREE_SIMULATION = prove
 (`!qs fuel mode env fe np cv0 s0 st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame 0(cv_type cv0) /\ ALL(\q.source_frame 0(cv_type(FST q)))qs /\
   source_cachedOK mode env st /\ source_actualCachedBlockAgree qs fuel mode fe np cv0 s0 st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\ source_fuelRuns
    (\f.source_checkBlockAgree(source_pureKnot mode f)env np cv0 s0 qs)T`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_AGREE;SOURCE_CACHED_PURE_RUN;
     SOURCE_CHECK_BLOCK_AGREE;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?vars0 body0 vars body middle.
   source_openPisAtFvars np(cv_type cv0)0=SOME(vars0,body0) /\
   source_openPisAtFvars np(cv_type(FST h))0=SOME(vars,body) /\ LENGTH vars=LENGTH vars0 /\
   source_actualCachedDomsAt np fuel mode fe SourceInvalid 0 vars(MAP source_fvarTypeD vars0)st=INR(T,middle) /\
   uc_equiv(SND h)s0=SOME T /\ source_actualCachedBlockAgree t fuel mode fe np cv0 s0 middle=INR(unit,next)`
   (X_CHOOSE_THEN `vars0:kexpr list`(X_CHOOSE_THEN `body0:kexpr`
    (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `body:kexpr`
     (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_AGREE;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_UNWRAP_RUN;
     SOURCE_LIFT_FUELED_TRUE;SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION;PAIR;FST;SND;
     SOURCE_OPEN_FIELD_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames 0(MAP source_fvarTypeD vars) /\
   source_rawFieldFrames 0(MAP source_fvarTypeD vars0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_checkDomsAt(source_pureKnot mode f)env SourceInvalid 0 vars(MAP source_fvarTypeD vars0)np)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode env next /\ source_fuelRuns
   (\f.source_checkBlockAgree(source_pureKnot mode f)env np cv0 s0 t)T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_checkDomsAt(source_pureKnot mode f)env SourceInvalid 0 vars
    (MAP source_fvarTypeD vars0)np=INR T /\
   source_checkBlockAgree(source_pureKnot mode f)env np cv0 s0 t=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_DOMS_AT_MONOTONE;SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_AGREE;SOURCE_BIND_SUCCESS;
     SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN
    ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE;FST;SND]]);;
let source_actual_cached_former_batch_theorems=[
 "SOURCE_FUEL_MONOTONE_CONSTANT",SOURCE_FUEL_MONOTONE_CONSTANT;
 "SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE",SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE;
 "SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE",SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_TELES_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_TELES_SIMULATION;
 "SOURCE_ORIGINAL_DOMS_AT_MONOTONE",SOURCE_ORIGINAL_DOMS_AT_MONOTONE;
 "SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION",SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION;
 "SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE",SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_AGREE_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_AGREE_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FORMER BATCH VERIFIED] %s\n%!" name)source_actual_cached_former_batch_theorems;;
