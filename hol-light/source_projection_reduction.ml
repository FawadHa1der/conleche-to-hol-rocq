(* Actual projection execution: literal preparation, stored guards, certificate
   result and source argument selection compose with constructor field laws. *)
open Con_leche;;
open Source_claims;;
open Source_inference;;
open Source_lambda;;
open Source_literal_ops;;
open Source_whnf_core;;
open Source_identity_unwrap;;
open Source_projection;;
open Source_projection_fields;;
open Source_projection_selected;;
let SOURCE_PROJECTION_REDUCTION_RUN = prove
 (`!mode r env d sn i e out. source_reduceProjCore mode r env d sn i e=INR(SOME out) ==>
   ?major entry us. source_projLitToCtor r env d e=INR major /\ Env_findProj env sn i=SOME entry /\
    getAppFn major=EConst(source_pe_ctor entry)us /\ i<source_pe_numfields entry /\
    LENGTH(getAppArgs major)=source_pe_numparams entry+source_pe_numfields entry /\
    LENGTH us=LENGTH(source_pe_levelparams entry) /\ source_entryFireOk entry us /\
    source_projCertAt env(source_verifiedChecks mode)(source_pe_ctor entry)(getAppArgs major) /\
    out=source_nth(source_pe_numparams entry+i)(getAppArgs major)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_PROJ_CORE;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `major:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[injectivity "sum";distinctness "option";LET_DEF;LET_END_DEF]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";injectivity "option";distinctness "option"]) THEN ASM_MESON_TAC[]);;
let SOURCE_PROJECTION_REDUCTION = prove
 (`!S cval env phi mode r d sn i e out. SetTheory S /\ GradedEnvModel S env cval /\
   source_projectionFields S cval env /\
   (!a b. source_call_whnf r env d a=INR b ==> source_redClaim S cval env phi d a b) /\
   source_reduceProjCore mode r env d sn i e=INR(SOME out) ==>
   source_redClaim S cval env phi d(EProj sn i e)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`sn:kname`;`i:num`;`e:kexpr`;`out:kexpr`]SOURCE_PROJECTION_REDUCTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `major:kexpr`(X_CHOOSE_THEN `entry:proj_entry`(X_CHOOSE_THEN `us:klevel list`STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `EProj sn i major` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_PROJECTION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_PROJ_LIT_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_PROJECTION_SELECTED THEN
    EXISTS_TAC `us:klevel list` THEN ASM_REWRITE_TAC[]]);;
let source_projection_reduction_theorems = [
 "SOURCE_PROJECTION_REDUCTION_RUN",SOURCE_PROJECTION_REDUCTION_RUN;
 "SOURCE_PROJECTION_REDUCTION",SOURCE_PROJECTION_REDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION REDUCTION VERIFIED] %s\n%!" name)source_projection_reduction_theorems;;
