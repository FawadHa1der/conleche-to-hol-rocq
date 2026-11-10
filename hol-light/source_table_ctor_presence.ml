(* The constructor list installed before table generation supplies every name
   referenced by a structure table; subsequent recursors preserve presence. *)
open Con_leche;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_table_records;;
open Source_projection_install;;
open Source_block_table_invariant;;
open Source_block_retention;;
open Source_table_names;;
let SOURCE_SUM_CTORS_RESOLVED = prove
 (`!cs np env. ALL(\c. ~(Env_find(source_consSumCtors np cs env)(cv_name(FST c))=NONE))cs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_CONS_SUM_CTORS] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`t:(constant_val#num)list`;`np:num`;
   `MK_env(CONS(CICtor(FST h)np(SND h))(env_consts env))(env_tables env)`]SOURCE_SUM_CTORS_PRESENT) THEN
  REWRITE_TAC[SOURCE_PRESENT_GROWTH] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal;distinctness "option"]);;
let SOURCE_BLOCK_CTORS_RESOLVED = prove
 (`!css np env. ALL(ALL(\c. ~(Env_find(source_consBlockCtors np css env)(cv_name(FST c))=NONE)))css`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_CONS_BLOCK_CTORS] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`h:(constant_val#num)list`;`np:num`;`env:kenv`]SOURCE_SUM_CTORS_RESOLVED) THEN
  MP_TAC(SPECL[`t:((constant_val#num)list)list`;`np:num`;`source_consSumCtors np h env`]SOURCE_BLOCK_CTORS_PRESENT) THEN
  REWRITE_TAC[SOURCE_PRESENT_GROWTH;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_ALL_ZIP_LEFT = prove
 (`!xs ys P. ALL(P:A->bool)xs ==> ALL(\q. P(FST q))(source_zip xs(ys:B list))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ZIP;ALL];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;ALL;FST] THEN ASM_MESON_TAC[]);;
let SOURCE_ALL_ZIP_RIGHT = prove
 (`!xs ys P. ALL(P:B->bool)ys ==> ALL(\q. P(SND q))(source_zip(xs:A list)ys)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ZIP;ALL];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;ALL;SND] THEN ASM_MESON_TAC[]);;
let SOURCE_TABLE_ARGS_RESOLVED = prove
 (`!ms css sortss env. ALL(ALL(\c. ~(Env_find env(cv_name(FST c))=NONE)))(css:((constant_val#num)list)list) ==>
   ALL(\entry. ALL(\c. ~(Env_find env(cv_name(FST c))=NONE))(FST(SND entry)))
    (source_zip(ms:source_member_shape list)(source_zip css(sortss:((klevel list)list)list)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL_ZIP_RIGHT THEN
  MATCH_MP_TAC SOURCE_ALL_ZIP_LEFT THEN ASM_REWRITE_TAC[ETA_AX]);;
let SOURCE_TABLE_STEP_CTORS = prove
 (`!ctors sortss p ms fe out. source_fullTableCtors fe /\
   ALL(\c. ~(source_fullFind fe(cv_name(FST c))=NONE))ctors /\ source_tableStep p ms ctors sortss fe=INR out ==>
   source_fullTableCtors out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:constant_val#num`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `t:(constant_val#num)list`(cases "list")) THENL
   [ALL_TAC;REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[]] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `t':(klevel list)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_TABLE_STEP;ALL;FST] THEN REPEAT GEN_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[SOURCE_STRUCT_TABLE_CTORS];
    REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[]]);;
let SOURCE_BLOCK_TABLES_CTORS = prove
 (`!entries p fe out. source_fullTableCtors fe /\
   ALL(\entry. ALL(\c. ~(source_fullFind fe(cv_name(FST c))=NONE))(FST(SND entry)))entries /\
   source_checkBlockTables p entries fe=INR out ==> source_fullTableCtors out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,`h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;FST;SND;SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTableCtors x /\ source_fullConsts x=source_fullConsts fe` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TABLE_STEP_CTORS;SOURCE_TABLE_STEP_EFFECT;SOURCE_STRUCT_PROJ_TABLE_CONSTANTS];ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`x:source_full_env`] THEN
  ASM_REWRITE_TAC[SOURCE_FULL_FIND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FULL_FIND]) THEN ASM_REWRITE_TAC[]);;
let source_table_ctor_presence_theorems = [
 "SOURCE_SUM_CTORS_RESOLVED",SOURCE_SUM_CTORS_RESOLVED;
 "SOURCE_BLOCK_CTORS_RESOLVED",SOURCE_BLOCK_CTORS_RESOLVED;
 "SOURCE_ALL_ZIP_LEFT",SOURCE_ALL_ZIP_LEFT;
 "SOURCE_ALL_ZIP_RIGHT",SOURCE_ALL_ZIP_RIGHT;
 "SOURCE_TABLE_ARGS_RESOLVED",SOURCE_TABLE_ARGS_RESOLVED;
 "SOURCE_TABLE_STEP_CTORS",SOURCE_TABLE_STEP_CTORS;
 "SOURCE_BLOCK_TABLES_CTORS",SOURCE_BLOCK_TABLES_CTORS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE CTOR PRESENCE VERIFIED] %s\n%!" name)source_table_ctor_presence_theorems;;
