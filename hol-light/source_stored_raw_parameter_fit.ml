(* A fitting original constructor telescope yields its stored common
   parameter fit through the retained, checker-derived parameter agreement. *)
open Con_leche;;
open Source_stored_ctor_parameters;;
open Source_fitted_ih_prefix;;
open Source_graph_recursor_value;;
open Source_ctor_parameter_parts;;
let SOURCE_LFP_RAW_COMMON_PARAMETERS = prove
 (`!S D cv cval env phi ps fs body values.
   source_lfpCtorParamLaw S D cv cval env /\
   cv_type cv=source_mkPis(APPEND ps fs)body /\ LENGTH ps=LENGTH(source_lfpParams D) /\
   source_spineFit S cval env phi(\i. st_empty S)(APPEND ps fs)values ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(\i. st_empty S)(source_lfpParams D)
    (source_take(LENGTH ps)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formerParameters(LENGTH(source_lfpParams D))cv=ps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_PARAMETER_FIELDS THEN EXISTS_TAC `source_mkPis fs body` THEN
    REWRITE_TAC[GSYM(ASSUME `LENGTH(ps:kexpr list)=LENGTH(source_lfpParams D)`);
      ASSUME `cv_type cv=source_mkPis(APPEND ps fs)body`;SOURCE_MK_PIS_APPEND;SOURCE_STRIP_MK_PIS];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi(\i. st_empty S)ps(source_take(LENGTH ps)values)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`LENGTH(ps:kexpr list)`;`APPEND(ps:kexpr list)fs`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`\i:num. st_empty S`;`values:V list`]SOURCE_SPINE_FIT_TAKE) THEN
    ASM_REWRITE_TAC[SOURCE_TAKE_APPEND_PREFIX];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpCtorParamLaw S D cv cval env` THEN REWRITE_TAC[SOURCE_LFP_CTOR_PARAM_LAW] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`phi:kname->num`;`source_take(LENGTH(ps:kexpr list))(values:V list)`]) THEN
  ASM_REWRITE_TAC[]);;
let source_stored_raw_parameter_fit_theorems=["SOURCE_LFP_RAW_COMMON_PARAMETERS",SOURCE_LFP_RAW_COMMON_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RAW PARAMETER FIT VERIFIED] %s\n%!" name)source_stored_raw_parameter_fit_theorems;;
