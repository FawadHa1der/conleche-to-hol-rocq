(* Literal generated-recursion sequencing: stream checks, elimination,
   class normalization, node agreement, generated types, rule overlay,
   entry flush, all generated rules and exit flush. *)
open Con_leche;;
open Source_actual_cached_class_nfs;;
open Source_actual_cached_class_ctors;;
open Source_actual_cached_rec_types;;
open Source_actual_cached_rule_checks;;
open Source_actual_cached_rule_overlay;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_install_guards;;
open Source_cached_invariant;;
open Source_cached_inference_simulation;;
open Source_fuel_run_composition;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_table_flatten;;
open Source_class_targets;;
open Source_class_fields;;
open Source_class_records;;
open Source_class_generate;;
open Source_class_read;;
open Source_rec_stage;;
open Source_rec_names;;
open Source_rec_typecheck;;
open Source_rec_rulecheck;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_CLASS_FORMER_TY = new_definition
 `source_indexedClassFormerTy fe cvs m=match source_majorMember m with
   SOME t -> INR(cv_type(source_getDefault cvs t(MK_constant_val NAnon [](EBVar 0))))
   | NONE -> match source_indexedFind fe(source_majorInd m) with
      SOME(CIIndAll cv caps) -> INR(source_instantiateLevels(cv_lparams cv)(source_majorLevels m)(cv_type cv))
      | _ -> source_fail SourceInternal SourceMissingContainer`;;
let SOURCE_INDEXED_CLASS_FORMER_TY_REFINEMENT = prove
 (`!fe env cvs. (!name.source_indexedFind fe name=Env_find env name) ==>
   source_indexedClassFormerTy fe cvs=source_classFormerTy env cvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_CLASS_FORMER_TY;SOURCE_CLASS_FORMER_TY]);;
let SOURCE_ACTUAL_CACHED_GEN_REC_CHECK = new_definition
 `source_actualCachedGenRecCheck fuel mode exclusive key fe p nested params tbl rd ms cvs block=
   source_cachedBind(source_cachedLift(source_targetRecPins p block))(\unused.
   source_cachedBind(source_actualCachedClassStreamRecs(source_bs_recs p)fuel mode exclusive key fe)(\stream.
   source_cachedBind(source_cachedLift(source_guard(0<source_blockK p)SourceInvalid SourceNoFormer))(\unused.
   source_cachedBind(source_cachedLift(source_guard(~(source_bs_large p /\
    ~source_blockLargeElimAllowed p(nested \/ EX(\m.source_majorMember m=NONE)ms)))
     SourceInvalid SourceLargePropElimination))(\unused.
   let formerTys=MAP cv_type cvs in
   source_cachedBind(source_actualCachedClassesNfs ms fuel mode fe p formerTys tbl)(\ms1.
   source_cachedBind(source_actualCachedClassesCtors ms1 fuel mode fe p formerTys rd ms1 0)(\ctors.
   source_cachedBind(source_cachedLift(source_guard
    (LENGTH(FILTER source_isMinor(source_readSlots rd))=ITLIST(+)(MAP LENGTH ctors)0)
     SourceInvalid SourceParameterMismatch))(\unused.
   source_cachedBind(source_cachedLift(source_resultMapM(source_indexedClassFormerTy fe cvs)ms1))(\tys.
   let g0=SourceClassGen(source_bs_nP p)params ms1 tys(source_readSlots rd)ctors
    (source_structElimLevel(source_bs_elim p)(source_bs_large p))[] in
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceFormerTelescope(source_prefixBinders g0)))(\pre.
   let g=source_genWithPrefix g0 pre in
   source_cachedBind(source_actualCachedClassRecTysOk(source_bs_recs p)fuel mode exclusive key fe g
    (source_blockK p)stream(source_readClasses rd))(\gens.
    source_actualCachedRuleTail fuel mode exclusive key fe p g gens(source_readClasses rd)))))))))))`;;
let SOURCE_ORIGINAL_GEN_REC_MONOTONE = prove
 (`!mode env p nested params tbl rd ms cvs block.source_fuelMonotone
   (\fuel.source_genRecCheck(source_pureKnot mode fuel)env p nested params tbl rd ms cvs block)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GEN_REC_CHECK] THEN
  source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_STREAM_RECS_MONOTONE] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASSES_NFS_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASSES_CTORS_MONOTONE] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN source_actual_constant_fuel_bind_tac THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_REC_TYS_MONOTONE] THEN
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_ORIGINAL_CLASS_RECS_RULES_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_GEN_REC_SIMULATION = prove
 (`!fuel mode exclusive key before p nested params tbl rd ms cvs block st out next.
   source_fullTablesWF before /\ source_envScoped(source_flattenEnv before) /\
   source_rulesScoped(source_flattenEnv before) /\ source_ruleRhsScoped(source_flattenEnv before) /\
   source_projectionScoped(source_flattenEnv before) /\
   ALL(source_frame 0)(MAP cv_type cvs) /\ ALL(source_frame(LENGTH params))params /\
   ALL(\m.source_majorOpeners m=params)ms /\
   source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedGenRecCheck fuel mode exclusive key(source_indexedMake before)
    p nested params tbl rd ms cvs block st=INR(out,next) ==>
   (!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   source_fuelRuns(\f.source_genRecCheck(source_pureKnot mode f)(source_flattenEnv before)
    p nested params tbl rd ms cvs block)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!name.source_indexedFind(source_indexedMake before)name=Env_find(source_flattenEnv before)name) /\
   (!name field.source_indexedFindProj(source_indexedMake before)name field=
     Env_findProj(source_flattenEnv before)name field)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND];
      REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_FIND_PROJ;SOURCE_INDEXED_MAKE_TABLE;
       GSYM SOURCE_FULL_FIND_PROJ] THEN ASM_SIMP_TAC[SOURCE_FULL_PROJECTION_REFINEMENT]];ALL_TAC] THEN
  SUBGOAL_THEN `?pins stream s1 ms1 s2 ctors s3 tys pre g gens s4.
   source_targetRecPins p block=INR pins /\ 0<source_blockK p /\
   ~(source_bs_large p /\ ~source_blockLargeElimAllowed p(nested \/ EX(\m.source_majorMember m=NONE)ms)) /\
   source_actualCachedClassStreamRecs(source_bs_recs p)fuel mode exclusive key(source_indexedMake before)st=INR(stream,s1) /\
   source_actualCachedClassesNfs ms fuel mode(source_indexedMake before)p(MAP cv_type cvs)tbl s1=INR(ms1,s2) /\
   source_actualCachedClassesCtors ms1 fuel mode(source_indexedMake before)p(MAP cv_type cvs)rd ms1 0 s2=INR(ctors,s3) /\
   LENGTH(FILTER source_isMinor(source_readSlots rd))=ITLIST(+)(MAP LENGTH ctors)0 /\
   source_resultMapM(source_classFormerTy(source_flattenEnv before)cvs)ms1=INR tys /\
   source_prefixBinders(SourceClassGen(source_bs_nP p)params ms1 tys(source_readSlots rd)ctors
    (source_structElimLevel(source_bs_elim p)(source_bs_large p))[])=SOME pre /\
   g=source_genWithPrefix(SourceClassGen(source_bs_nP p)params ms1 tys(source_readSlots rd)ctors
    (source_structElimLevel(source_bs_elim p)(source_bs_large p))[])pre /\
   source_actualCachedClassRecTysOk(source_bs_recs p)fuel mode exclusive key(source_indexedMake before)g
    (source_blockK p)stream(source_readClasses rd)s3=INR(gens,s4) /\
   source_actualCachedRuleTail fuel mode exclusive key(source_indexedMake before)p g gens(source_readClasses rd)s4=INR(out,next)`
   (X_CHOOSE_THEN `pins:bool`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `ms1:source_target_major list`
     (X_CHOOSE_THEN `s2:source_cached_state`(X_CHOOSE_THEN `ctors:(source_class_ctor list)list`
      (X_CHOOSE_THEN `s3:source_cached_state`(X_CHOOSE_THEN `tys:kexpr list`
       (X_CHOOSE_THEN `pre:kexpr list`(X_CHOOSE_THEN `g:source_class_gen`
        (X_CHOOSE_THEN `gens:constant_val list`(X_CHOOSE_THEN `s4:source_cached_state` STRIP_ASSUME_TAC)))))))))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_GEN_REC_CHECK;LET_DEF;LET_END_DEF;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
     SOURCE_INDEXED_CLASS_FORMER_TY_REFINEMENT];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s1 /\
   ALL(\cv.source_frame 0(cv_type cv))stream /\
   source_fuelRuns(\f.source_classStreamRecs(source_pureKnot mode f)(source_flattenEnv before)(source_bs_recs p))stream`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms`
   ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s2 /\
   source_fuelRuns(\f.source_classesNfs(source_pureKnot mode f)(source_flattenEnv before)p(MAP cv_type cvs)tbl ms)ms1`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASSES_NFS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m.source_majorOpeners m=params)ms1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASSES_NFS_EXACT_OPENERS;SOURCE_FUEL_RUNS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms1`
   ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s3 /\
   source_fuelRuns(\f.source_classesCtors(source_pureKnot mode f)(source_flattenEnv before)p(MAP cv_type cvs)rd ms1 0 ms1)ctors`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASSES_CTORS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s4 /\
   source_fuelRuns(\f.source_classRecTysOk(source_pureKnot mode f)(source_flattenEnv before)g
    (source_blockK p)(source_bs_recs p)stream(source_readClasses rd))gens`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_genClasses g=ms1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GEN_WITH_PREFIX_FIELDS;SOURCE_GENCLASSES];ALL_TAC] THEN
  SUBGOAL_THEN `(!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   source_fuelRuns(\f.source_classRecsRulesOk(source_pureKnot mode f)(source_flattenEnv before)
    (source_classFeR p ms1 gens(source_readClasses rd)(source_flattenEnv before))g
    (source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd))out`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_RULE_TAIL_SIMULATION;SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.
   source_classStreamRecs(source_pureKnot mode f)(source_flattenEnv before)(source_bs_recs p)=INR stream /\
   source_classesNfs(source_pureKnot mode f)(source_flattenEnv before)p(MAP cv_type cvs)tbl ms=INR ms1 /\
   source_classesCtors(source_pureKnot mode f)(source_flattenEnv before)p(MAP cv_type cvs)rd ms1 0 ms1=INR ctors /\
   source_classRecTysOk(source_pureKnot mode f)(source_flattenEnv before)g(source_blockK p)
    (source_bs_recs p)stream(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk(source_pureKnot mode f)(source_flattenEnv before)
    (source_classFeR p ms1 gens(source_readClasses rd)(source_flattenEnv before))g
    (source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR out` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_FIVE THEN ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_STREAM_RECS_MONOTONE;
     SOURCE_ORIGINAL_CLASSES_NFS_MONOTONE;SOURCE_ORIGINAL_CLASSES_CTORS_MONOTONE;
     SOURCE_ORIGINAL_CLASS_REC_TYS_MONOTONE;SOURCE_ORIGINAL_CLASS_RECS_RULES_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;
     SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_gen_rec_theorems=[
 "SOURCE_INDEXED_CLASS_FORMER_TY_REFINEMENT",SOURCE_INDEXED_CLASS_FORMER_TY_REFINEMENT;
 "SOURCE_ORIGINAL_GEN_REC_MONOTONE",SOURCE_ORIGINAL_GEN_REC_MONOTONE;
 "SOURCE_ACTUAL_CACHED_GEN_REC_SIMULATION",SOURCE_ACTUAL_CACHED_GEN_REC_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED GEN REC VERIFIED] %s\n%!" name)source_actual_cached_gen_rec_theorems;;
