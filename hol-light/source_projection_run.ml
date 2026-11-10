(* Successful projection inference exposes the exact stored body and guards. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
open Source_infer_full_sound;;
open Source_identity_unwrap;;
let SOURCE_LEVELS_RANGE = prove
 (`!e ks us. source_fvarRange(source_instantiateLevels ks us e)=source_fvarRange e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_FVARRANGE] THEN MESON_TAC[]);;
let SOURCE_LEVELS_BOUND = prove
 (`!e ks us. source_bvarBound(source_instantiateLevels ks us e)=source_bvarBound e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_BVARBOUND] THEN MESON_TAC[]);;
let SOURCE_PROJECTION_RUN = prove
 (`!env sn i e te out. source_inferProjection env sn i e te=INR out ==>
   ?us entry. getAppFn te=EConst sn us /\ Env_findProj env sn i=SOME entry /\
    LENGTH(getAppArgs te)=source_pe_numparams entry /\ LENGTH us=LENGTH(source_pe_levelparams entry) /\
    source_entryFireOk entry us /\ out=source_typeAt entry us(getAppArgs te)e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_PROJECTION] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn te`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;
    SOURCE_GUARD_SUCCESS;injectivity "sum"]) THEN ASM_MESON_TAC[]);;
let SOURCE_PROJECTION_NOT_PI = prove
 (`!env sn i e A B out. ~(source_inferProjection env sn i e(EForall A B)=INR out)`,
  REWRITE_TAC[SOURCE_INFER_PROJECTION;getAppFn;SOURCE_FAIL;distinctness "sum"]);;
let source_projection_run_theorems = [
 "SOURCE_LEVELS_RANGE",SOURCE_LEVELS_RANGE;
 "SOURCE_LEVELS_BOUND",SOURCE_LEVELS_BOUND;
 "SOURCE_PROJECTION_RUN",SOURCE_PROJECTION_RUN;
 "SOURCE_PROJECTION_NOT_PI",SOURCE_PROJECTION_NOT_PI];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION RUN VERIFIED] %s\n%!" name)source_projection_run_theorems;;
