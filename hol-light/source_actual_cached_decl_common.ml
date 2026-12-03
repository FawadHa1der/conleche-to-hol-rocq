(* ParsedC's common header and unpushed value check. The original
   declaration type and checked value are retained literally; the
   concrete six-slot core performs every inference/conversion call. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_cached_calls;;
open Source_cached_call_composition;;
open Source_cached_comparison_lists;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_cached_guard_frames;;
open Source_cached_inference_operations;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_split_checks;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_CHECK_CONSTANT = new_definition
 `source_actualCachedCheckConstant fuel mode exclusive key fe cv=
   source_cachedBind(source_cachedInstallHeader exclusive key fe cv)(\unused.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)0(cv_type cv))(\tty.
   source_cachedBind(source_cachedEnsureSort(source_actualCachedKnot fuel mode fe)0 tty)(\u.
    source_cachedPure T)))`;;
let SOURCE_ACTUAL_CACHED_CHECK_VALUE = new_definition
 `source_actualCachedCheckValue fuel mode exclusive key fe cv value=
   source_cachedBind(source_cachedInstallValue exclusive key fe cv value)(\unused.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)0 value)(\ty.
   source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0 ty(cv_type cv))(\ok.
    source_cachedRequire ok SourceInvalid SourceCoreReductionUnsupported)))`;;
let SOURCE_ACTUAL_CACHED_CHECK_DEFN_CI = new_definition
 `source_actualCachedCheckDefnCI fuel mode exclusive key fe cv value hint=
   source_cachedBind(source_actualCachedCheckValue fuel mode exclusive key fe cv value)
    (\unused.source_cachedPure(CIDefn cv value hint))`;;
let SOURCE_ACTUAL_CACHED_CHECK_OPAQUE_CI = new_definition
 `source_actualCachedCheckOpaqueCI fuel mode exclusive key fe cv value=
   source_cachedBind(source_actualCachedCheckValue fuel mode exclusive key fe cv value)
    (\unused.source_cachedPure(CIAxiom cv))`;;
let SOURCE_ACTUAL_CACHED_CONSTANT_TRACE = prove
 (`!fuel mode exclusive key fe cv st unit next.
   source_actualCachedCheckConstant fuel mode exclusive key fe cv st=INR(unit,next) <=>
   unit=T /\ ?guardUnit s1 tty s2 u.
    source_cachedInstallHeader exclusive key fe cv st=INR(guardUnit,s1) /\
    source_cachedCallInfer(source_actualCachedKnot fuel mode fe)0(cv_type cv)s1=INR(tty,s2) /\
    source_cachedEnsureSort(source_actualCachedKnot fuel mode fe)0 tty s2=INR(u,next)`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_CONSTANT;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_VALUE_TRACE = prove
 (`!fuel mode exclusive key fe cv value st unit next.
   source_actualCachedCheckValue fuel mode exclusive key fe cv value st=INR(unit,next) <=>
   unit=T /\ ?guardUnit s1 ty s2.
    source_cachedInstallValue exclusive key fe cv value st=INR(guardUnit,s1) /\
    source_cachedCallInfer(source_actualCachedKnot fuel mode fe)0 value s1=INR(ty,s2) /\
    source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0 ty(cv_type cv)s2=INR(T,next)`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_VALUE;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN
  MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION = prove
 (`!fuel mode env exclusive key fe cv st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\
   source_actualCachedCheckConstant fuel mode exclusive key fe cv st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\ source_frame 0(cv_type cv) /\
   source_splitInstallHeader env cv=INR T /\
   source_fuelRuns(\originalFuel.source_checkConstantVal(source_pureKnot mode originalFuel)env cv)T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `guardUnit=T /\ s1=st /\ source_cachedOK mode env s1 /\
   source_splitInstallHeader env cv=INR T /\ source_frame 0(cv_type cv)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_HEADER_RUN;SOURCE_CACHED_PURE_HEADER_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_frame 0 tty /\
   source_fuelRuns(\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0(cv_type cv))tty`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_ensureSort(source_pureKnot mode originalFuel)env 0 tty)u`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_SORT_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0(cv_type cv)`;
    `\originalFuel.source_ensureSort(source_pureKnot mode originalFuel)env 0 tty`;
    `tty:kexpr`;`u:klevel`] SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`0`;`cv_type cv`]
       SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN REWRITE_TAC[SOURCE_CACHED_UNARY_PURE];
      REWRITE_TAC[SOURCE_KNOT_SORT_FAMILY_MONOTONE]];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_CONSTANT_RUN] THEN
    ASM_MESON_TAC[SOURCE_SPLIT_HEADER_RUN]]);;
let SOURCE_ACTUAL_CACHED_VALUE_SIMULATION = prove
 (`!fuel mode env exclusive key fe cv value st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame 0(cv_type cv) /\
   source_actualCachedCheckValue fuel mode exclusive key fe cv value st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\ source_frame 0 value /\
   source_splitInstallValue env cv value=INR T /\
   source_fuelRuns(\originalFuel.source_checkValue(source_pureKnot mode originalFuel)env cv value)T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_VALUE_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `guardUnit=T /\ s1=st /\ source_cachedOK mode env s1 /\
   source_splitInstallValue env cv value=INR T /\ source_frame 0 value` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_VALUE_RUN;SOURCE_CACHED_PURE_VALUE_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_frame 0 ty /\
   source_fuelRuns(\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0 value)ty`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 0 ty(cv_type cv))T`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0 value`;
    `\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 0 ty(cv_type cv)`;
    `ty:kexpr`;`T`] SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`0`;`value:kexpr`]
       SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN REWRITE_TAC[SOURCE_CACHED_UNARY_PURE];
      MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE]];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_VALUE_RUN] THEN
    ASM_MESON_TAC[SOURCE_SPLIT_VALUE_RUN]]);;
let SOURCE_ACTUAL_CACHED_DEFN_CI_SIMULATION = prove
 (`!fuel mode env exclusive key fe cv value hint st ci next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame 0(cv_type cv) /\
   source_actualCachedCheckDefnCI fuel mode exclusive key fe cv value hint st=INR(ci,next) ==>
   ci=CIDefn cv value hint /\ source_cachedOK mode env next /\ source_frame 0 value /\
   source_fuelRuns(\originalFuel.source_checkValue(source_pureKnot mode originalFuel)env cv value)T`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DEFN_CI;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_SIMULATION]);;
let SOURCE_ACTUAL_CACHED_OPAQUE_CI_SIMULATION = prove
 (`!fuel mode env exclusive key fe cv value st ci next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame 0(cv_type cv) /\
   source_actualCachedCheckOpaqueCI fuel mode exclusive key fe cv value st=INR(ci,next) ==>
   ci=CIAxiom cv /\ source_cachedOK mode env next /\ source_frame 0 value /\
   source_fuelRuns(\originalFuel.source_checkValue(source_pureKnot mode originalFuel)env cv value)T`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_OPAQUE_CI;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_SIMULATION]);;
let source_actual_cached_decl_common_theorems=[
 "SOURCE_ACTUAL_CACHED_CONSTANT_TRACE",SOURCE_ACTUAL_CACHED_CONSTANT_TRACE;
 "SOURCE_ACTUAL_CACHED_VALUE_TRACE",SOURCE_ACTUAL_CACHED_VALUE_TRACE;
 "SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION",SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION;
 "SOURCE_ACTUAL_CACHED_VALUE_SIMULATION",SOURCE_ACTUAL_CACHED_VALUE_SIMULATION;
 "SOURCE_ACTUAL_CACHED_DEFN_CI_SIMULATION",SOURCE_ACTUAL_CACHED_DEFN_CI_SIMULATION;
 "SOURCE_ACTUAL_CACHED_OPAQUE_CI_SIMULATION",SOURCE_ACTUAL_CACHED_OPAQUE_CI_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED DECL COMMON VERIFIED] %s\n%!" name)source_actual_cached_decl_common_theorems;;
