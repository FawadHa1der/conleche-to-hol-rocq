(* The stream headers and generated recursor types use their literal
   guards. Generated closedness failures are internal errors, unlike
   ordinary declarations; only successful traces are identified below. *)
open Con_leche;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_block_former;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_knot;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_comparison_lists;;
open Source_cached_install_guards;;
open Source_cached_parameter_walk;;
open Source_cached_resolution_walk;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_rec_typecheck;;
open Source_rec_scope;;
open Source_class_records;;
open Source_class_generate;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_split_checks;;
open Source_constants;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_CLASS_CONST_OK = new_definition
 `source_actualCachedClassConstOk fuel mode exclusive key fe cv=
   source_cachedBind(source_cachedLift(source_guard(source_indexedFind fe(cv_name cv)=NONE)
    SourceInvalid SourceDuplicateName))(\unused.
   source_cachedBind(source_cachedLift(source_guard(~MEM(cv_name cv)source_reservedBasisNames)
    SourceInvalid SourceReservedName))(\unused.
   source_cachedBind(source_cachedLift(source_guard(source_nameNodup(cv_lparams cv))
    SourceInvalid SourceDuplicateLevels))(\unused.
   source_cachedBind(source_cachedLift(source_guard(source_bvarBound(cv_type cv)=0)
    SourceInternal SourceLooseVariable))(\unused.
   source_cachedBind(source_cachedLift(source_guard(~source_hasFvar(cv_type cv))
    SourceInternal SourceFreeVariable))(\unused.
   source_cachedBind(source_cachedLift(source_guard(source_exprParams(cv_lparams cv)(cv_type cv))
    SourceInvalid SourceUndeclaredLevel))(\unused.
   source_cachedBind(source_cachedLift(source_guard(source_cachedConstsResolve exclusive key fe(cv_type cv))
    (if source_mentionsConst source_sorryAxName(cv_type cv) then SourceUnsupported else SourceInvalid)
     SourceUnresolvedConstant))(\unused.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)0(cv_type cv))(\ty.
   source_cachedBind(source_cachedEnsureSort(source_actualCachedKnot fuel mode fe)0 ty)(\u.
    source_cachedPure T)))))))))`;;
let SOURCE_ACTUAL_CACHED_CLASS_CONST_SUCCESS = prove
 (`!fuel mode exclusive key fe cv st unit next.
   source_actualCachedClassConstOk fuel mode exclusive key fe cv st=INR(unit,next) <=>
   source_actualCachedCheckConstant fuel mode exclusive key fe cv st=INR(unit,next)`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_CONST_OK;SOURCE_ACTUAL_CACHED_CHECK_CONSTANT;
   SOURCE_CACHED_INSTALL_HEADER;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
   SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_PARAMS_DEFINED_SPEC] THEN
  MESON_TAC[]);;
let SOURCE_ORIGINAL_CLASS_CONST_MONOTONE = prove
 (`!mode env cv.source_fuelMonotone(\f.source_classConstOk(source_pureKnot mode f)env cv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_CLASS_CONST_UNIT;SOURCE_CLASS_CONST_ACCEPTANCE;
   REWRITE_RULE[SOURCE_FUEL_MONOTONE] SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_CLASS_CONST_SIMULATION = prove
 (`!fuel mode env exclusive key fe cv st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\
   source_actualCachedClassConstOk fuel mode exclusive key fe cv st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\ source_frame 0(cv_type cv) /\
   source_fuelRuns(\f.source_classConstOk(source_pureKnot mode f)env cv)T`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_CONST_SUCCESS] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION;SOURCE_FUEL_RUNS;SOURCE_CLASS_CONST_ACCEPTANCE]);;
let SOURCE_ACTUAL_CACHED_CLASS_REC_TY_OK = new_definition
 `source_actualCachedClassRecTyOk fuel mode exclusive key fe g k rc cvi c=
   let ci=source_getDefault(source_genClasses g)c source_defaultMajor in
   source_cachedBind(source_cachedLift(source_guard
    (source_rs_tgt rc=(match source_majorMember ci with SOME t -> t | NONE -> k))
     SourceInvalid SourceNonValidOccurrence))(\unused.
   source_cachedBind(source_cachedLift(source_guard
    (source_rs_rP rc=source_genNumParams g+LENGTH(source_genSlots g) /\
     source_rs_mI rc=source_rs_rP rc+source_majorNumIndices ci)
     SourceInvalid SourceParameterMismatch))(\unused.
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceFormerTelescope(source_classGenRecTy g c)))(\ty.
   let cvg=MK_constant_val(cv_name(source_rs_cvR rc))(cv_lparams(source_rs_cvR rc))ty in
   source_cachedBind(source_actualCachedClassConstOk fuel mode exclusive key fe cvg)(\unused.
   source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0(cv_type cvi)(cv_type cvg))(\ok.
   source_cachedBind(source_cachedLift(source_guard ok SourceInvalid SourceFormerSort))(\unused.
    source_cachedPure cvg))))))`;;
let SOURCE_ORIGINAL_CLASS_REC_TY_MONOTONE = prove
 (`!mode env g k rc cvi c.source_fuelMonotone
   (\f.source_classRecTyOk(source_pureKnot mode f)env g k rc cvi c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_REC_TY_OK;LET_DEF;LET_END_DEF] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_CONST_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASS_REC_TY_SIMULATION = prove
 (`!fuel mode env exclusive key fe g k rc cvi c st cvg next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame 0(cv_type cvi) /\ source_cachedOK mode env st /\
   source_actualCachedClassRecTyOk fuel mode exclusive key fe g k rc cvi c st=INR(cvg,next) ==>
   source_cachedOK mode env next /\ source_closedWithParams(cv_lparams cvg)(cv_type cvg) /\
   source_fuelRuns(\f.source_classRecTyOk(source_pureKnot mode f)env g k rc cvi c)cvg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_rs_tgt rc=(match source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)
    with SOME t -> t | NONE -> k) /\
   source_rs_rP rc=source_genNumParams g+LENGTH(source_genSlots g) /\
   source_rs_mI rc=source_rs_rP rc+source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor) /\
   source_classGenRecTy g c=SOME(cv_type cvg) /\
   cvg=MK_constant_val(cv_name(source_rs_cvR rc))(cv_lparams(source_rs_cvR rc))(cv_type cvg) /\
   ?unit middle.source_actualCachedClassConstOk fuel mode exclusive key fe cvg st=INR(unit,middle) /\
    source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0(cv_type cvi)(cv_type cvg)middle=INR(T,next)`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TY_OK;LET_DEF;LET_END_DEF;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_RUN;
     SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;cv_type];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame 0(cv_type cvg) /\
   source_fuelRuns(\f.source_classConstOk(source_pureKnot mode f)env cvg)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_CONST_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_call_defeq(source_pureKnot mode f)env 0(cv_type cvi)(cv_type cvg))T`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_fuelRuns(\f.source_classRecTyOk(source_pureKnot mode f)env g k rc cvi c)cvg`
   ASSUME_TAC THENL
   [SUBGOAL_THEN `?f.source_classConstOk(source_pureKnot mode f)env cvg=INR T /\
     source_call_defeq(source_pureKnot mode f)env 0(cv_type cvi)(cv_type cvg)=INR T` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_CONST_MONOTONE] THEN
      MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_REC_TY_OK;LET_DEF;LET_END_DEF;
       SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN] THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_REC_TYPE_SCOPED]);;
let SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_OK = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe g k cvs cs.
   source_actualCachedClassRecTysOk [] fuel mode exclusive key fe g k cvs cs=source_cachedPure []) /\
  (!rc rcs fuel mode exclusive key fe g k cvs cs.
   source_actualCachedClassRecTysOk(CONS rc rcs)fuel mode exclusive key fe g k cvs cs=
   match cvs,cs with CONS cv rest,CONS c more ->
    source_cachedBind(source_actualCachedClassRecTyOk fuel mode exclusive key fe g k rc cv c)(\x.
    source_cachedBind(source_actualCachedClassRecTysOk rcs fuel mode exclusive key fe g k rest more)(\xs.
     source_cachedPure(CONS x xs)))
   | _ -> source_cachedThrow(MK_source_error SourceInternal SourceFormerTelescope))`;;
let SOURCE_ORIGINAL_CLASS_REC_TYS_MONOTONE = prove
 (`!rcs mode env g k cvs cs.source_fuelMonotone
   (\f.source_classRecTysOk(source_pureKnot mode f)env g k rcs cvs cs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;SOURCE_FUEL_MONOTONE_THROW] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_REC_TY_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_SIMULATION = prove
 (`!rcs fuel mode env exclusive key fe g k cvs cs st gens next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\cv.source_frame 0(cv_type cv))cvs /\ source_cachedOK mode env st /\
   source_actualCachedClassRecTysOk rcs fuel mode exclusive key fe g k cvs cs st=INR(gens,next) ==>
   source_cachedOK mode env next /\ ALL(\cv.source_closedWithParams(cv_lparams cv)(cv_type cv))gens /\
   source_fuelRuns(\f.source_classRecTysOk(source_pureKnot mode f)env g k rcs cvs cs)gens`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_OK;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_REC_TYS_OK;SOURCE_FUEL_RUNS_PURE;ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_OK;SOURCE_CACHED_THROW_NO_RUN;ALL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?cv middle rest.
   source_actualCachedClassRecTyOk fuel mode exclusive key fe g k h h' h'' st=INR(cv,middle) /\
   source_actualCachedClassRecTysOk t fuel mode exclusive key fe g k t' t'' middle=INR(rest,next) /\
   gens=CONS cv rest`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `rest:constant_val list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_closedWithParams(cv_lparams cv)(cv_type cv) /\
   source_fuelRuns(\f.source_classRecTyOk(source_pureKnot mode f)env g k h h' h'')cv`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TY_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ ALL(\cv.source_closedWithParams(cv_lparams cv)(cv_type cv))rest /\
   source_fuelRuns(\f.source_classRecTysOk(source_pureKnot mode f)env g k t t' t'')rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL] THEN
  SUBGOAL_THEN `?f.source_classRecTyOk(source_pureKnot mode f)env g k h h' h''=INR cv /\
   source_classRecTysOk(source_pureKnot mode f)env g k t t' t''=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_REC_TY_MONOTONE;SOURCE_ORIGINAL_CLASS_REC_TYS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_REC_TYS_OK;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe.source_actualCachedClassStreamRecs [] fuel mode exclusive key fe=source_cachedPure []) /\
  (!rc rcs fuel mode exclusive key fe.
   source_actualCachedClassStreamRecs(CONS rc rcs)fuel mode exclusive key fe=
   source_cachedBind(source_actualCachedCheckConstant fuel mode exclusive key fe(source_rs_cvR rc))(\unused.
   source_cachedBind(source_actualCachedClassStreamRecs rcs fuel mode exclusive key fe)(\cvs.
    source_cachedPure(CONS(source_rs_cvR rc)cvs))))`;;
let SOURCE_ORIGINAL_CLASS_STREAM_RECS_MONOTONE = prove
 (`!rcs mode env.source_fuelMonotone(\f.source_classStreamRecs(source_pureKnot mode f)env rcs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_STREAM_RECS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_STREAM_RECS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS_SIMULATION = prove
 (`!rcs fuel mode env exclusive key fe st cvs next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\
   source_actualCachedClassStreamRecs rcs fuel mode exclusive key fe st=INR(cvs,next) ==>
   source_cachedOK mode env next /\ cvs=MAP source_rs_cvR rcs /\ ALL(\cv.source_frame 0(cv_type cv))cvs /\
   source_fuelRuns(\f.source_classStreamRecs(source_pureKnot mode f)env rcs)cvs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_STREAM_RECS;SOURCE_FUEL_RUNS_PURE;MAP;ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?unit middle rest.
   source_actualCachedCheckConstant fuel mode exclusive key fe(source_rs_cvR h)st=INR(unit,middle) /\
   source_actualCachedClassStreamRecs t fuel mode exclusive key fe middle=INR(rest,next) /\
   cvs=CONS(source_rs_cvR h)rest`
   (X_CHOOSE_THEN `unit:bool`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `rest:constant_val list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame 0(cv_type(source_rs_cvR h)) /\
   source_fuelRuns(\f.source_checkConstantVal(source_pureKnot mode f)env(source_rs_cvR h))T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ rest=MAP source_rs_cvR t /\
   ALL(\cv.source_frame 0(cv_type cv))rest /\
   source_fuelRuns(\f.source_classStreamRecs(source_pureKnot mode f)env t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP;ALL] THEN
  SUBGOAL_THEN `?f.source_checkConstantVal(source_pureKnot mode f)env(source_rs_cvR h)=INR T /\
   source_classStreamRecs(source_pureKnot mode f)env t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_ORIGINAL_CLASS_STREAM_RECS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_STREAM_RECS;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_rec_types_theorems=[
 "SOURCE_ACTUAL_CACHED_CLASS_CONST_SUCCESS",SOURCE_ACTUAL_CACHED_CLASS_CONST_SUCCESS;
 "SOURCE_ORIGINAL_CLASS_CONST_MONOTONE",SOURCE_ORIGINAL_CLASS_CONST_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_CONST_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_CONST_SIMULATION;
 "SOURCE_ORIGINAL_CLASS_REC_TY_MONOTONE",SOURCE_ORIGINAL_CLASS_REC_TY_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_REC_TY_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_REC_TY_SIMULATION;
 "SOURCE_ORIGINAL_CLASS_REC_TYS_MONOTONE",SOURCE_ORIGINAL_CLASS_REC_TYS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_SIMULATION;
 "SOURCE_ORIGINAL_CLASS_STREAM_RECS_MONOTONE",SOURCE_ORIGINAL_CLASS_STREAM_RECS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED REC TYPES VERIFIED] %s\n%!" name)source_actual_cached_rec_types_theorems;;
