(* Class-key canonicalization and the actual outside-major inference pins.
   The checked output guard is used to recover the necessary input bound;
   no unverified pre-pass frame assumption is introduced. *)
open Con_leche;;
open Level_compare;;
open Source_actual_cached_knot;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_block_prefix;;
open Source_actual_cached_constructor;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_call_composition;;
open Source_cached_install_guards;;
open Source_cached_memo_lanes;;
open Source_cached_bulk_step_joins;;
open Source_fuel_run_composition;;
open Source_target_params;;
open Source_target_major;;
open Source_class_targets;;
open Source_class_records;;
open Source_class_read;;
open Source_block_shape;;
open Source_block_parameter_frames;;
open Source_block_bindings;;
open Source_block_crest;;
open Source_ordinary_frames;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_nest_syntax;;
open Source_seed_argument_frames;;
open Source_restored_normal_closure;;
open Source_nat_reduction;;
open Source_canonical_return_head;;
open Source_rule_split;;
open Plain_rule;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_table_flatten;;
open Source_nest_records;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
let SOURCE_CANON_PARAMS_RANGE_INPUT = prove
 (`!e params.source_fvarRange(source_targetCanonParams params e)<=LENGTH params ==>
   source_fvarRange e<=LENGTH params`,
  REWRITE_TAC[SOURCE_TARGET_CANON_PARAMS] THEN MATCH_MP_TAC expr_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE;UC_MAX_LE;LE_0] THEN
  TRY(MESON_TAC[]) THEN REWRITE_TAC[SOURCE_NTH_OPTION] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FVARRANGE] THEN ASM_ARITH_TAC);;
let SOURCE_CANON_PARAMS_CHECKED_FRAME = prove
 (`!params e d.ALL(source_frame d)params /\
   source_bvarBound(source_targetCanonParams params e)=0 /\
   source_fvarRange(source_targetCanonParams params e)<=LENGTH params ==>
   source_frame d(source_targetCanonParams params e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange e<=LENGTH params` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CANON_PARAMS_RANGE_INPUT];ALL_TAC] THEN
  SUBGOAL_THEN `source_bvarBound e=0` ASSUME_TAC THENL
   [MP_TAC(SPECL[`e:kexpr`;`source_nthOption(params:kexpr list)`]SOURCE_REPLACE_CLOSED_IMAGES_BOUND) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[ALL_EL;SOURCE_FRAME];
      ASM_REWRITE_TAC[GSYM SOURCE_TARGET_CANON_PARAMS] THEN MESON_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TARGET_CANON_PARAMS] THEN MATCH_MP_TAC SOURCE_RESTORE_BINDINGS_FRAME THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_CLASS_KEY_FRAMES = prove
 (`!np params key out.LENGTH params=np /\ ALL(source_frame np)params /\
   source_classKeyOf np params key=INR out ==>
   ALL(source_frame np)(source_classArgs out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_KEY_OF_RUN] THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL(\x.source_bvarBound x=0 /\ source_fvarRange x<=np)(source_classArgs out)` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_KEY_CANON;SOURCE_CLASS_ARGS;ALL_MAP;o_DEF] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_CANON_PARAMS_CHECKED_FRAME]);;
let SOURCE_ACTUAL_CACHED_PIN_TYS = new_recursive_definition list_RECURSION
 `(!fuel mode fe d.source_actualCachedPinTys [] fuel mode fe d=source_cachedPure T) /\
  (!x xs fuel mode fe d.source_actualCachedPinTys(CONS x xs)fuel mode fe d=
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d x)(\unused.
    source_actualCachedPinTys xs fuel mode fe d))`;;
let SOURCE_ORIGINAL_PIN_TYS_MONOTONE = prove
 (`!xs mode env d.source_fuelMonotone(\f.source_targetPinTys(source_pureKnot mode f)env d xs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PIN_TYS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TARGET_PIN_TYS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ASM_REWRITE_TAC[]]);;
let SOURCE_ACTUAL_CACHED_PIN_TYS_SIMULATION = prove
 (`!xs fuel mode env fe d st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame d)xs /\ source_cachedOK mode env st /\
   source_actualCachedPinTys xs fuel mode fe d st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\f.source_targetPinTys(source_pureKnot mode f)env d xs)T`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_PIN_TYS;SOURCE_CACHED_PURE_RUN;SOURCE_TARGET_PIN_TYS;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty middle.source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d h st=INR(ty,middle) /\
   source_actualCachedPinTys t fuel mode fe d middle=INR(unit,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PIN_TYS;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d h)ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\f.source_targetPinTys(source_pureKnot mode f)env d t)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_call_infer(source_pureKnot mode f)env d h=INR ty /\
   source_targetPinTys(source_pureKnot mode f)env d t=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;SOURCE_ORIGINAL_PIN_TYS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_TARGET_PIN_TYS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_MAJOR_PINS = new_definition
 `source_actualCachedMajorPins fuel mode fe rp m=
   match source_majorMember m with SOME t -> source_cachedPure T | NONE ->
   source_cachedBind(source_actualCachedPinTys(source_majorArgs m)fuel mode fe rp)(\unused.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)rp
    (mkAppN(EConst(source_majorInd m)(source_majorLevels m))(source_majorArgs m)))(\unused.
     source_cachedPure T))`;;
let SOURCE_ORIGINAL_MAJOR_PINS_MONOTONE = prove
 (`!mode env rp m.source_fuelMonotone(\f.source_targetMajorPins(source_pureKnot mode f)env rp m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_PINS] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_PIN_TYS_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN
  MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE]);;
let SOURCE_ACTUAL_CACHED_MAJOR_PINS_SIMULATION = prove
 (`!fuel mode env fe rp m st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   (source_majorMember m=NONE ==> ALL(source_frame rp)(source_majorArgs m)) /\
   source_cachedOK mode env st /\ source_actualCachedMajorPins fuel mode fe rp m st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\f.source_targetMajorPins(source_pureKnot mode f)env rp m)T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THENL
   [ALL_TAC;
    UNDISCH_TAC `source_actualCachedMajorPins fuel mode fe rp m st=INR(unit,next)` THEN
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_MAJOR_PINS;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS;
     SOURCE_TARGET_MAJOR_PINS] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?u s1 ty s2.
   source_actualCachedPinTys(source_majorArgs m)fuel mode fe rp st=INR(u,s1) /\
   source_cachedCallInfer(source_actualCachedKnot fuel mode fe)rp
    (mkAppN(EConst(source_majorInd m)(source_majorLevels m))(source_majorArgs m))s1=INR(ty,s2) /\
   unit=T /\ next=s2`
   (X_CHOOSE_THEN `u:bool`(X_CHOOSE_THEN `s1:source_cached_state`
    (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_MAJOR_PINS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\
   source_fuelRuns(\f.source_targetPinTys(source_pureKnot mode f)env rp(source_majorArgs m))T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PIN_TYS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame rp(mkAppN(EConst(source_majorInd m)(source_majorLevels m))(source_majorArgs m))`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;SOURCE_FRAME_CONSTANT];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_fuelRuns
   (\f.source_call_infer(source_pureKnot mode f)env rp
    (mkAppN(EConst(source_majorInd m)(source_majorLevels m))(source_majorArgs m)))ty`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_targetPinTys(source_pureKnot mode f)env rp(source_majorArgs m)=INR T /\
   source_call_infer(source_pureKnot mode f)env rp
    (mkAppN(EConst(source_majorInd m)(source_majorLevels m))(source_majorArgs m))=INR ty` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN ASM_MESON_TAC[SOURCE_ORIGINAL_PIN_TYS_MONOTONE;
     SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_TARGET_MAJOR_PINS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_TARGET_OUTSIDE_ARGS_FRAMED = prove
 (`!env p ctors pfvs fvs ty m d.ALL(source_frame d)(getAppArgs ty) /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m /\ source_majorMember m=NONE ==>
   ALL(source_frame d)(source_majorArgs m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n.ALL(source_frame d)(source_take n(getAppArgs ty))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RULE_TAKE;RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g -> let tm=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC tm(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;
   LET_DEF;LET_END_DEF;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in
   if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_MAJORMEMBER;distinctness "option"]) THEN
  ASM_REWRITE_TAC[SOURCE_MAJORARGS]);;
let SOURCE_CHECKED_CLASS_KEYS_FRAMES = prove
 (`!keys np params out.LENGTH params=np /\ ALL(source_frame np)params /\
   source_resultMapM(source_classKeyOf np params)keys=INR out ==>
   ALL(\k.ALL(source_frame np)(source_classArgs k))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RESULT_MAP_M;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_CHECKED_CLASS_KEY_FRAMES]);;
let SOURCE_ACTUAL_CACHED_CLASS_MAJORS = new_recursive_definition list_RECURSION
 `(!fuel mode fe p ctors params.source_actualCachedClassMajors [] fuel mode fe p ctors params=source_cachedPure []) /\
  (!key keys fuel mode fe p ctors params.source_actualCachedClassMajors(CONS key keys)fuel mode fe p ctors params=
   source_cachedBind(source_cachedLift(source_targetMajorOf(source_flattenEnv(source_indexedEnv fe))p ctors params params
    (mkAppN(EConst(source_classInd key)(source_classLevels key))(source_classArgs key))))(\m.
   source_cachedBind(source_actualCachedMajorPins fuel mode fe(source_bs_nP p)m)(\unused.
   source_cachedBind(source_actualCachedClassMajors keys fuel mode fe p ctors params)(\ms.
    source_cachedPure(CONS m ms)))))`;;
let SOURCE_ORIGINAL_CLASS_MAJORS_MONOTONE = prove
 (`!keys mode env p ctors params.source_fuelMonotone
   (\f.source_classMajors(source_pureKnot mode f)env p ctors params keys)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_MAJORS] THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_MAJOR_PINS_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASS_MAJORS_SIMULATION = prove
 (`!keys fuel mode env fe p ctors params st ms next.
   env=source_flattenEnv(source_indexedEnv fe) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\k.ALL(source_frame(source_bs_nP p))(source_classArgs k))keys /\ source_cachedOK mode env st /\
   source_actualCachedClassMajors keys fuel mode fe p ctors params st=INR(ms,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classMajors(source_pureKnot mode f)env p ctors params keys)ms`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_MAJORS;SOURCE_CACHED_PURE_RUN;SOURCE_CLASS_MAJORS;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m unit middle rest.
   source_targetMajorOf env p ctors params params
    (mkAppN(EConst(source_classInd h)(source_classLevels h))(source_classArgs h))=INR m /\
   source_actualCachedMajorPins fuel mode fe(source_bs_nP p)m st=INR(unit,middle) /\
   source_actualCachedClassMajors t fuel mode fe p ctors params middle=INR(rest,next) /\ ms=CONS m rest`
   (X_CHOOSE_THEN `m:source_target_major`(X_CHOOSE_THEN `unit:bool`
    (X_CHOOSE_THEN `middle:source_cached_state`(X_CHOOSE_THEN `rest:source_target_major list` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_MAJORS;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_majorMember m=NONE ==>
   ALL(source_frame(source_bs_nP p))(source_majorArgs m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_OUTSIDE_ARGS_FRAMED;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_targetMajorPins(source_pureKnot mode f)env(source_bs_nP p)m)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_MAJOR_PINS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classMajors(source_pureKnot mode f)env p ctors params t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_targetMajorPins(source_pureKnot mode f)env(source_bs_nP p)m=INR T /\
   source_classMajors(source_pureKnot mode f)env p ctors params t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_MAJOR_PINS_MONOTONE;SOURCE_ORIGINAL_CLASS_MAJORS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_CHECK_BLOCK_CLASSES = new_definition
 `source_actualCachedCheckBlockClasses fuel mode fe p params ctors=
  source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceFormerTelescope
    (source_classRead(source_bs_nP p)(source_classNPcOf p(source_flattenEnv(source_indexedEnv fe)))(source_bs_recs p))))(\rd.
  source_cachedBind(source_cachedLift(source_resultMapM(source_classKeyOf(source_bs_nP p)params)(source_classes rd)))(\keys.
  source_cachedBind(source_actualCachedClassMajors keys fuel mode fe p ctors params)(\ms.
  source_cachedBind(source_cachedLift(source_guard
    (ALL(\t.LENGTH(FILTER(\m.source_majorMember m=SOME t)ms)=1)(list_of_seq I(source_blockK p)))
    SourceInvalid SourceNonValidOccurrence))(\unused.source_cachedPure(rd,ms)))))`;;
let SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE = prove
 (`!mode env p params ctors.source_fuelMonotone
   (\f.source_checkBlockClasses(source_pureKnot mode f)env p params ctors)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_MAJORS_MONOTONE] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_SIMULATION = prove
 (`!fuel mode env fe p params ctors st rd ms next.
   env=source_flattenEnv(source_indexedEnv fe) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   LENGTH params=source_bs_nP p /\ ALL(source_frame(source_bs_nP p))params /\ source_cachedOK mode env st /\
   source_actualCachedCheckBlockClasses fuel mode fe p params ctors st=INR((rd,ms),next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_checkBlockClasses(source_pureKnot mode f)env p params ctors)(rd,ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?keys.
   source_classRead(source_bs_nP p)(source_classNPcOf p env)(source_bs_recs p)=SOME rd /\
   source_resultMapM(source_classKeyOf(source_bs_nP p)params)(source_classes rd)=INR keys /\
   source_actualCachedClassMajors keys fuel mode fe p ctors params st=INR(ms,next) /\
   ALL(\t.LENGTH(FILTER(\m.source_majorMember m=SOME t)ms)=1)(list_of_seq I(source_blockK p))`
   (X_CHOOSE_THEN `keys:source_class_key list` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CHECK_BLOCK_CLASSES;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;PAIR_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\k.ALL(source_frame(source_bs_nP p))(source_classArgs k))keys` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_CLASS_KEYS_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classMajors(source_pureKnot mode f)env p ctors params keys)ms`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_MAJORS_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CLASS_PREFIX_SIMULATION = prove
 (`!fuel mode exclusive key before p isRec st fe1 cvs p1 ctors sorts middle ctx holes rd ms next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedBlockCtorPrefix fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR((fe1,cvs,p1,ctors,sorts),middle) /\
   source_blockNestCtx p1 cvs(source_indexedFind fe1)=INR(ctx,holes) /\
   source_actualCachedCheckBlockClasses fuel mode fe1 p1(source_ctxParams ctx)ctors middle=INR((rd,ms),next) ==>
   source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))next /\
   source_blockNestCtx p1 cvs(Env_find(source_flattenEnv(source_indexedEnv fe1)))=INR(ctx,holes) /\
   ?f.source_checkBlockInds(source_pureKnot mode f)(source_flattenEnv before)p isRec=
      INR(source_flattenEnv(source_indexedEnv fe1),cvs,p1) /\
    source_checkBlockCtors(source_pureKnot mode f)(source_flattenEnv(source_indexedEnv fe1))
     (source_flattenEnv(source_indexedEnv fe1))p1(source_zip(source_bs_members p1)cvs)=INR(ctors,sorts) /\
    source_checkBlockClasses(source_pureKnot mode f)(source_flattenEnv(source_indexedEnv fe1))p1
     (source_ctxParams ctx)ctors=INR(rd,ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `before:source_full_env`;`p:source_block_shape`;`isRec:bool`;`st:source_cached_state`;
    `fe1:source_indexed_env`;`cvs:constant_val list`;`p1:source_block_shape`;
    `ctors:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`middle:source_cached_state`]
    SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_SIMULATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedFind fe1=Env_find(source_flattenEnv(source_indexedEnv fe1)) /\
   (!name field.source_indexedFindProj fe1 name field=
    Env_findProj(source_flattenEnv(source_indexedEnv fe1))name field)` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `fe1=source_indexedMake(source_indexedEnv fe1)`] THEN
    REWRITE_TAC[SOURCE_INDEXED_MAKE_ENV;FUN_EQ_THM;SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND;
     SOURCE_INDEXED_FIND_PROJ;SOURCE_INDEXED_MAKE_TABLE;GSYM SOURCE_FULL_FIND_PROJ] THEN
    ASM_SIMP_TAC[SOURCE_FULL_PROJECTION_REFINEMENT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv.source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs`
   ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_ctxParams ctx)=source_bs_nP p1 /\
   ALL(source_frame(source_bs_nP p1))(source_ctxParams ctx)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_PARAMETER_FRAMES;SOURCE_BLOCK_CONTEXT_GEOMETRY;
     SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNUMPARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))next /\
   source_fuelRuns(\f.source_checkBlockClasses(source_pureKnot mode f)
    (source_flattenEnv(source_indexedEnv fe1))p1(source_ctxParams ctx)ctors)(rd,ms)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_INDS_MONOTONE;SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE;
    SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE;SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[]);;
let source_actual_cached_classes_theorems=[
 "SOURCE_CANON_PARAMS_RANGE_INPUT",SOURCE_CANON_PARAMS_RANGE_INPUT;
 "SOURCE_CANON_PARAMS_CHECKED_FRAME",SOURCE_CANON_PARAMS_CHECKED_FRAME;
 "SOURCE_CHECKED_CLASS_KEY_FRAMES",SOURCE_CHECKED_CLASS_KEY_FRAMES;
 "SOURCE_ORIGINAL_PIN_TYS_MONOTONE",SOURCE_ORIGINAL_PIN_TYS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_PIN_TYS_SIMULATION",SOURCE_ACTUAL_CACHED_PIN_TYS_SIMULATION;
 "SOURCE_ORIGINAL_MAJOR_PINS_MONOTONE",SOURCE_ORIGINAL_MAJOR_PINS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_MAJOR_PINS_SIMULATION",SOURCE_ACTUAL_CACHED_MAJOR_PINS_SIMULATION;
 "SOURCE_TARGET_OUTSIDE_ARGS_FRAMED",SOURCE_TARGET_OUTSIDE_ARGS_FRAMED;
 "SOURCE_CHECKED_CLASS_KEYS_FRAMES",SOURCE_CHECKED_CLASS_KEYS_FRAMES;
 "SOURCE_ORIGINAL_CLASS_MAJORS_MONOTONE",SOURCE_ORIGINAL_CLASS_MAJORS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_MAJORS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_MAJORS_SIMULATION;
 "SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE",SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_SIMULATION;
 "SOURCE_ACTUAL_CACHED_BLOCK_CLASS_PREFIX_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_CLASS_PREFIX_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED CLASSES VERIFIED] %s\n%!" name)source_actual_cached_classes_theorems;;
