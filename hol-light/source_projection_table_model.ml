(* Adding projection entries preserves existing semantic declarations.
   Interpretation uses the unchanged constants, while both grading
   predicates retain the availability of earlier projection names. *)
open Con_leche;;
open Graded_kernel;;
open Source_table_graded_transfer;;
let SOURCE_WELLDENOTED_TABLE_GROWTH = prove
 (`!e S cval env out phi rho.
   env_consts out=env_consts env /\
   (!tn i. (?entry. Env_findProj env tn i=SOME entry) ==>
            ?entry. Env_findProj out tn i=SOME entry) /\
   WellDenoted S cval env e phi rho ==>
   WellDenoted S cval out e phi rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`rho:num->V`,`rho:num->V`) THEN
  SPEC_TAC(`phi:kname->num`,`phi:kname->num`) THEN
  SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[WellDenoted] THEN
  ASM_SIMP_TAC[SOURCE_INTERP_SAME_CONSTANTS;SOURCE_LITERAL_SAME_CONSTANTS;
    SOURCE_TABLE_FIND_SAME_CONSTANTS] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_ENV_MODEL_TABLE_GROWTH = prove
 (`!S cval env out.
   env_consts out=env_consts env /\
   (!tn i. (?entry. Env_findProj env tn i=SOME entry) ==>
            ?entry. Env_findProj out tn i=SOME entry) /\
   EnvModel_pred S env cval ==> EnvModel_pred S out cval`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `EnvModel_pred S env cval`) THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS;SOURCE_INTERP_SAME_CONSTANTS] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_WELLDENOTED_TABLE_GROWTH]);;
let SOURCE_GRADED_MODEL_TABLE_GROWTH = prove
 (`!S cval env out.
   env_consts out=env_consts env /\
   (!tn i. (?entry. Env_findProj env tn i=SOME entry) ==>
            ?entry. Env_findProj out tn i=SOME entry) /\
   GradedEnvModel S env cval ==> GradedEnvModel S out cval`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `GradedEnvModel S env cval`) THEN REWRITE_TAC[GradedEnvModel] THEN STRIP_TAC THEN
  REWRITE_TAC[GradedEnvModel] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ENV_MODEL_TABLE_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS] THEN
    ASM_MESON_TAC[SOURCE_GRADED_TABLE_GROWTH];
    ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS] THEN
    ASM_MESON_TAC[SOURCE_GRADED_TABLE_GROWTH]]);;
let source_projection_table_model_theorems=[
 "SOURCE_WELLDENOTED_TABLE_GROWTH",SOURCE_WELLDENOTED_TABLE_GROWTH;
 "SOURCE_ENV_MODEL_TABLE_GROWTH",SOURCE_ENV_MODEL_TABLE_GROWTH;
 "SOURCE_GRADED_MODEL_TABLE_GROWTH",SOURCE_GRADED_MODEL_TABLE_GROWTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE MODEL VERIFIED] %s\n%!" name)source_projection_table_model_theorems;;
