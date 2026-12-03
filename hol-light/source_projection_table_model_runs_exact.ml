(* Source-only connection from the executed table checker to its model
   invariant. Original table/history sources are unchanged. No theorem in
   this file has been compiled or checked. All fuel choices are preserved:
   table execution has no source_core or source_pureKnot argument. *)
open Con_leche;;
open Source_lambda;;
open Source_projection_install;;
open Source_block_table_invariant;;
open Source_table_records;;
open Source_table_field_laws;;
open Source_table_graded_transfer;;
open Source_basis_grading;;
open Source_projection_accepted_table_entries_exact;;
open Source_projection_table_model;;

let SOURCE_ACCEPTED_TABLE_MODEL_EXACT = prove
 (`!S cval n cn lps np nf s guards cv fe out.
   GradedEnvModel S (source_flattenEnv fe) cval /\
   source_checkStructProjTable n cn lps np nf s guards cv fe=INR out ==>
   GradedEnvModel S (source_flattenEnv out) cval`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:kname`;`cn:kname`;`lps:kname list`;`np:num`;`nf:num`;`s:klevel`;
    `guards:klevel list`;`cv:constant_val`;`fe:source_full_env`;`out:source_full_env`]
    SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_GRADED_MODEL_TABLE_GROWTH THEN
  EXISTS_TAC `source_flattenEnv fe` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;env_consts];
    MAP_EVERY X_GEN_TAC[`tn:kname`;`i:num`] THEN
    ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let SOURCE_TABLE_STEP_MODEL_EXACT = prove
 (`!ctors sortss S cval p ms fe out.
   GradedEnvModel S (source_flattenEnv fe) cval /\
   source_tableStep p ms ctors sortss fe=INR out ==>
   GradedEnvModel S (source_flattenEnv out) cval`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;
    `p:source_block_shape`;`ms:source_member_shape`;`fe:source_full_env`;`out:source_full_env`]
    SOURCE_TABLE_STEP_EFFECT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`
      (X_CHOOSE_THEN `sorts:klevel list` ASSUME_TAC)))) THENL
   [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;
    `cv_name(source_ms_cvT ms)`;`cv_name cv`;`source_blockLps p`;`source_bs_nP p`;`nf:num`;
    `source_bs_resSort p`;`source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts`;
    `cv:constant_val`;`fe:source_full_env`;`out:source_full_env`]SOURCE_ACCEPTED_TABLE_MODEL_EXACT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;

let SOURCE_BLOCK_TABLES_MODEL_EXACT = prove
 (`!entries S cval p fe out.
   GradedEnvModel S (source_flattenEnv fe) cval /\
   source_checkBlockTables p entries fe=INR out ==>
   GradedEnvModel S (source_flattenEnv out) cval`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "modelTableIH") THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
    `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC[`ms:source_member_shape`;`ctors:(constant_val#num)list`;`sortss:(klevel list)list`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkBlockTables p(CONS(ms,ctors,sortss)t)fe=INR out` THEN
  REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `GradedEnvModel S (source_flattenEnv mid) cval` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`p:source_block_shape`;`ms:source_member_shape`;
      `fe:source_full_env`;`mid:source_full_env`]SOURCE_TABLE_STEP_MODEL_EXACT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  USE_THEN "modelTableIH"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;
    `p:source_block_shape`;`mid:source_full_env`;`out:source_full_env`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;

let SOURCE_ACCEPTED_TABLE_CHECKING_TRANSFER_EXACT = prove
 (`!S checkval checkEnv cval n cn lps np nf s guards cv fe out.
   GradedTransfer S checkval checkEnv cval(source_flattenEnv fe) /\
   source_checkStructProjTable n cn lps np nf s guards cv fe=INR out ==>
   GradedTransfer S checkval checkEnv cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:kname`;`cn:kname`;`lps:kname list`;`np:num`;`nf:num`;`s:klevel`;
    `guards:klevel list`;`cv:constant_val`;`fe:source_full_env`;`out:source_full_env`]
    SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv fe`] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER]);;

let source_projection_table_model_runs_exact_theorems=[
 "SOURCE_ACCEPTED_TABLE_MODEL_EXACT",SOURCE_ACCEPTED_TABLE_MODEL_EXACT;
 "SOURCE_TABLE_STEP_MODEL_EXACT",SOURCE_TABLE_STEP_MODEL_EXACT;
 "SOURCE_BLOCK_TABLES_MODEL_EXACT",SOURCE_BLOCK_TABLES_MODEL_EXACT;
 "SOURCE_ACCEPTED_TABLE_CHECKING_TRANSFER_EXACT",SOURCE_ACCEPTED_TABLE_CHECKING_TRANSFER_EXACT];;
let ()=List.iter(fun(name,th)->
 if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TABLE MODEL RUNS EXACT VERIFIED] %s\n%!" name)
 source_projection_table_model_runs_exact_theorems;;
