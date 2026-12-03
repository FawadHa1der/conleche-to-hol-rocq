(* Concrete normalization and checking of one block former. Syntactic
   telescopes take the source fast path; normalized telescopes are
   rebuilt and checked again before the former is accepted. *)
open Con_leche;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_block_telescope;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_knot_fuel_monotone;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_block_formers;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE = prove
 (`!mode env cv.source_fuelMonotone(\fuel.source_checkConstantVal(source_pureKnot mode fuel)env cv)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `value=T` SUBST_ALL_TAC THENL [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;
   REWRITE_RULE[SOURCE_CACHED_UNARY_PURE](SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FUEL_MONO);
   SOURCE_KNOT_ENSURE_SORT_FUEL_MONO]);;
let SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE = new_definition
 `source_actualCachedSumTeleNormalize fuel mode exclusive key fe cv n cv0=
   source_cachedBind(source_actualCachedWhnfTelescope n fuel mode fe 0(cv_type cv0))(\q.
   let cv'=MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope(FST q)0(ESort(SND q))) in
   source_cachedBind(source_actualCachedCheckConstant fuel mode exclusive key fe cv')(\unused.
    source_cachedPure(cv',SND q)))`;;
let SOURCE_ACTUAL_CACHED_SUM_TELE = new_definition
 `source_actualCachedSumTele fuel mode exclusive key fe cv n cv0=
   match source_stripPis n(cv_type cv0) with
    SOME(ds,ESort s) -> source_cachedPure(cv0,s)
   | _ -> source_actualCachedSumTeleNormalize fuel mode exclusive key fe cv n cv0`;;
let source_actual_sum_tele_cases_tac : tactic =
  STRUCT_CASES_TAC(ISPEC `source_stripPis n(cv_type cv0)`(cases "option")) THENL
   [ALL_TAC;
    SUBGOAL_THEN `?ds body.(a:kexpr list#kexpr)=(ds,body)`
     (X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC)) THENL
     [MESON_TAC[PAIR];ALL_TAC] THEN
    STRUCT_CASES_TAC(ISPEC `body:kexpr`(cases "kexpr"))];;
let SOURCE_ORIGINAL_SUM_TELE_FALLBACK = prove
 (`!r env cv n cv0.~(?ds s.source_stripPis n(cv_type cv0)=SOME(ds,ESort s)) ==>
   source_checkSumTele r env cv n cv0=
   source_bind(source_whnfTelescope r env 0 n(cv_type cv0))(\q.
    let cv'=MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope(FST q)0(ESort(SND q))) in
    source_bind(source_checkConstantVal r env cv')(\unused.INR(cv',SND q)))`,
  REPEAT GEN_TAC THEN source_actual_sum_tele_cases_tac THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_SUM_TELE;distinctness "option";injectivity "option";
   distinctness "kexpr";injectivity "kexpr";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE = prove
 (`!fuel mode exclusive key fe cv n cv0 st q next.
   source_actualCachedSumTele fuel mode exclusive key fe cv n cv0 st=INR(q,next) <=>
   (?ds s.source_stripPis n(cv_type cv0)=SOME(ds,ESort s) /\ q=(cv0,s) /\ next=st) \/
   (~(?ds s.source_stripPis n(cv_type cv0)=SOME(ds,ESort s)) /\
    source_actualCachedSumTeleNormalize fuel mode exclusive key fe cv n cv0 st=INR(q,next))`,
  REPEAT GEN_TAC THEN source_actual_sum_tele_cases_tac THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE;SOURCE_CACHED_PURE_RUN;
   distinctness "option";injectivity "option";distinctness "kexpr";injectivity "kexpr";PAIR_EQ] THEN
  MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_SIMULATION = prove
 (`!fuel mode env exclusive key fe cv n cv0 st q next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame 0(cv_type cv0) /\ source_cachedOK mode env st /\
   source_actualCachedSumTeleNormalize fuel mode exclusive key fe cv n cv0 st=INR(q,next) ==>
   source_cachedOK mode env next /\ source_frame 0(cv_type(FST q)) /\
   ?f ds s.source_whnfTelescope(source_pureKnot mode f)env 0 n(cv_type cv0)=INR(ds,s) /\
    source_checkConstantVal(source_pureKnot mode f)env
     (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))=INR T /\
    q=(MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)),s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ds s middle unit.
   source_actualCachedWhnfTelescope n fuel mode fe 0(cv_type cv0)st=INR((ds,s),middle) /\
   source_actualCachedCheckConstant fuel mode exclusive key fe
    (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))middle=INR(unit,next) /\
   q=(MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)),s)`
   (X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `s:klevel`
    (X_CHOOSE_THEN `middle:source_cached_state`(X_CHOOSE_THEN `unit:bool` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE;LET_DEF;LET_END_DEF;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_whnfTelescope(source_pureKnot mode f)env 0 n(cv_type cv0))(ds,s)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_frame 0(cv_type(MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))) /\
   source_fuelRuns(\f.source_checkConstantVal(source_pureKnot mode f)env
    (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s))))T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[FST] THEN
  SUBGOAL_THEN `?f.source_whnfTelescope(source_pureKnot mode f)env 0 n(cv_type cv0)=INR(ds,s) /\
   source_checkConstantVal(source_pureKnot mode f)env
    (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))=INR T`
   (X_CHOOSE_TAC `f:num`) THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE;SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE];
    MAP_EVERY EXISTS_TAC [`f:num`;`ds:kexpr list`;`s:klevel`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_ACTUAL_CACHED_SUM_TELE_SIMULATION = prove
 (`!fuel mode env exclusive key fe cv n cv0 st q next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame 0(cv_type cv0) /\ source_cachedOK mode env st /\
   source_actualCachedSumTele fuel mode exclusive key fe cv n cv0 st=INR(q,next) ==>
   source_cachedOK mode env next /\ source_frame 0(cv_type(FST q)) /\
   source_fuelRuns(\f.source_checkSumTele(source_pureKnot mode f)env cv n cv0)q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[FST;SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_SUM_TELE_SYNTACTIC];
    SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame 0(cv_type(FST q)) /\
     ?f ds s.source_whnfTelescope(source_pureKnot mode f)env 0 n(cv_type cv0)=INR(ds,s) /\
      source_checkConstantVal(source_pureKnot mode f)env
       (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))=INR T /\
      q=(MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)),s)`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_SIMULATION];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `f:num` THEN
    ASM_SIMP_TAC[SOURCE_ORIGINAL_SUM_TELE_FALLBACK;SOURCE_BIND_INR;FST;SND;LET_DEF;LET_END_DEF]]);;
let SOURCE_ORIGINAL_SUM_TELE_MONOTONE = prove
 (`!mode env cv n cv0.source_fuelMonotone
   (\f.source_checkSumTele(source_pureKnot mode f)env cv n cv0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?ds s.source_stripPis n(cv_type cv0)=SOME(ds,ESort s)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `s:klevel` ASSUME_TAC)) THEN
    ASM_SIMP_TAC[SOURCE_SUM_TELE_SYNTACTIC;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ORIGINAL_SUM_TELE_FALLBACK;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TELE = new_definition
 `source_actualCachedBlockTele fuel mode exclusive key fe np ms=
   source_cachedBind(source_actualCachedCheckConstant fuel mode exclusive key fe(source_ms_cvT ms))(\unused.
   source_cachedBind(source_actualCachedSumTele fuel mode exclusive key fe(source_ms_cvT ms)
     (np+source_ms_nIdx ms)(source_ms_cvT ms))(\q.
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceFormerTelescope
     (source_stripPis(np+source_ms_nIdx ms)(cv_type(FST q)))))(\t.
   source_cachedBind(source_cachedRequire(SND t=ESort(SND q))SourceInternal SourceFormerSort)
     (\unused.source_cachedPure q))))`;;
let SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION = prove
 (`!fuel mode env exclusive key fe np ms st q next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\
   source_actualCachedBlockTele fuel mode exclusive key fe np ms st=INR(q,next) ==>
   source_cachedOK mode env next /\ source_frame 0(cv_type(FST q)) /\
   source_fuelRuns(\f.source_checkBlockTele(source_pureKnot mode f)env np ms)q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?unit middle ds.
   source_actualCachedCheckConstant fuel mode exclusive key fe(source_ms_cvT ms)st=INR(unit,middle) /\
   source_actualCachedSumTele fuel mode exclusive key fe(source_ms_cvT ms)
     (np+source_ms_nIdx ms)(source_ms_cvT ms)middle=INR(q,next) /\
   source_stripPis(np+source_ms_nIdx ms)(cv_type(FST q))=SOME(ds,ESort(SND q))`
   (X_CHOOSE_THEN `unit:bool`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN;
     SOURCE_UNWRAP_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame 0(cv_type(source_ms_cvT ms)) /\
   source_fuelRuns(\f.source_checkConstantVal(source_pureKnot mode f)env(source_ms_cvT ms))T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame 0(cv_type(FST q)) /\
   source_fuelRuns(\f.source_checkSumTele(source_pureKnot mode f)env(source_ms_cvT ms)
    (np+source_ms_nIdx ms)(source_ms_cvT ms))q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_checkConstantVal(source_pureKnot mode f)env(source_ms_cvT ms)=INR T /\
   source_checkSumTele(source_pureKnot mode f)env(source_ms_cvT ms)
    (np+source_ms_nIdx ms)(source_ms_cvT ms)=INR q` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_ORIGINAL_SUM_TELE_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BLOCK_TELE_RUN] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_block_former_theorems=[
 "SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE",SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;
 "SOURCE_ORIGINAL_SUM_TELE_FALLBACK",SOURCE_ORIGINAL_SUM_TELE_FALLBACK;
 "SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE",SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE;
 "SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_SIMULATION",SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_SIMULATION;
 "SOURCE_ACTUAL_CACHED_SUM_TELE_SIMULATION",SOURCE_ACTUAL_CACHED_SUM_TELE_SIMULATION;
 "SOURCE_ORIGINAL_SUM_TELE_MONOTONE",SOURCE_ORIGINAL_SUM_TELE_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BLOCK FORMER VERIFIED] %s\n%!" name)source_actual_cached_block_former_theorems;;
