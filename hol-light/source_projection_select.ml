(* Factor the source projection selector after literal preparation. This is
   an equation for the existing dispatcher, with all stored guards retained. *)
open Con_leche;;
open Source_whnf_core;;
open Source_shift_bulk;;
open Source_projection_fields;;
let SOURCE_PROJECTION_SELECT = new_definition
 `source_projectionSelect mode env sn i c = match Env_findProj env sn i with
  SOME entry -> (match getAppFn c with EConst k us ->
   let args=getAppArgs c in
   if k=source_pe_ctor entry /\ i<source_pe_numfields entry /\
    LENGTH args=source_pe_numparams entry+source_pe_numfields entry /\
    LENGTH us=LENGTH(source_pe_levelparams entry) /\ source_entryFireOk entry us then
     if source_projCertAt env(source_verifiedChecks mode)k args then
      SOME(source_nth(source_pe_numparams entry+i)args) else NONE
   else NONE | _ -> NONE) | NONE -> NONE`;;
let SOURCE_PROJECTION_SELECT_REFERENCE = prove
 (`!mode r env d sn i c. source_reduceProjCore mode r env d sn i c=
   source_bind(source_projLitToCtor r env d c)(\w. INR(source_projectionSelect mode env sn i w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_PROJ_CORE] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_PROJECTION_SELECT] THEN
  STRUCT_CASES_TAC(ISPEC `Env_findProj env sn i`(cases "option")) THEN REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn w`(cases "kexpr")) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_DEPTH_PROJECTION_CERT = prove
 (`!env verified c xs p. source_projCertAt env verified c(MAP(source_depthShift p)xs) <=> source_projCertAt env verified c xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJ_CERT_AT;SOURCE_PROJ_CERT;LENGTH_MAP]);;
let SOURCE_DEPTH_PROJECTION_SELECT = prove
 (`!mode env sn i c p. source_projectionSelect mode env sn i(source_depthShift p c)=
   source_optionMap(source_depthShift p)(source_projectionSelect mode env sn i c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_SELECT;SOURCE_DEPTH_SHIFT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `Env_findProj env sn i`(cases "option")) THEN REWRITE_TAC[SOURCE_OPTION_MAP] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn c`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP;SOURCE_DEPTH_PROJECTION_CERT;LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_NTH]) THEN REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_NTH]);;
let SOURCE_PROJECTION_SELECT_FRAME = prove
 (`!mode env d sn i c v. source_frame d c /\ source_projectionSelect mode env sn i c=SOME v ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_SELECT] THEN
  STRUCT_CASES_TAC(ISPEC `Env_findProj env sn i`(cases "option")) THEN REWRITE_TAC[distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn c`(cases "kexpr")) THEN REWRITE_TAC[distinctness "option";LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_FIELD_INDEX_BOUND;SOURCE_NTH_MEM;ALL_MEM]);;
let source_projection_select_theorems = [
 "SOURCE_PROJECTION_SELECT_REFERENCE",SOURCE_PROJECTION_SELECT_REFERENCE;
 "SOURCE_DEPTH_PROJECTION_CERT",SOURCE_DEPTH_PROJECTION_CERT;
 "SOURCE_DEPTH_PROJECTION_SELECT",SOURCE_DEPTH_PROJECTION_SELECT;
 "SOURCE_PROJECTION_SELECT_FRAME",SOURCE_PROJECTION_SELECT_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION SELECT VERIFIED] %s\n%!" name)source_projection_select_theorems;;
