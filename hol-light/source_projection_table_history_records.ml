(* Table installation cannot create a recursor or a container record.
   Exact unchanged constant lookup carries the constructed history and
   native container records through the executed table fold. *)
open Con_leche;;
open Source_projection_table_growth;;
open Source_table_graded_transfer;;
open Source_resolution_reading;;
open Source_container_history_retained_entry;;
open Source_container_recursor_history;;
open Source_container_supported_transfer;;
open Source_container_static_state;;
open Source_container_lfp_state;;
open Source_positivity_expansion_scope;;
open Source_target_major;;
open Source_nest_context;;
open Source_nest_records;;
let SOURCE_POS_EXPANSION_SAME_CONSTANTS = prove
 (`!env out blocks roots. env_consts out=env_consts env ==>
   (source_posExpansionScope out blocks roots <=> source_posExpansionScope env blocks roots)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE;SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND] THEN
  ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS]);;
let SOURCE_CONTAINER_RECURSOR_HISTORY_TABLE_GROWTH = prove
 (`!S cval env out.
   env_consts out=env_consts env /\
   (!sn i. (?entry. Env_findProj env sn i=SOME entry) ==>
      ?entry. Env_findProj out sn i=SOME entry) /\
   source_containerRecursorHistoryState S cval env ==>
   source_containerRecursorHistoryState S cval out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env cval out /\ GradedTransfer S cval env cval out`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS];
      MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TABLE_GROWTH THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_RECURSOR_HISTORY_STATE] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`] THEN
  ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CONTAINER_RECURSOR_HISTORY_RETAINED_ENTRY THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`;`cv:constant_val`;`mi:num`;`rp:num`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_CONTAINER_SUPPORTED_TABLE_GROWTH = prove
 (`!S env cval out blocks.
   env_consts out=env_consts env /\
   (!sn i. (?entry. Env_findProj env sn i=SOME entry) ==>
      ?entry. Env_findProj out sn i=SOME entry) /\
   source_lfpContainerSupportedState S env cval blocks ==>
   source_lfpContainerSupportedState S out cval blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_CONTAINER_SUPPORTED_TRANSFER THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TABLE_GROWTH THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS];
    ASM_SIMP_TAC[SOURCE_POS_EXPANSION_SAME_CONSTANTS] THEN
    ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
      SOURCE_LFP_CONTAINER_FORMER_STATE]]);;
let SOURCE_CONTAINER_STATIC_TABLE_CONSTANTS = prove
 (`!S cval env out blocks.
   env_consts out=env_consts env /\ source_lfpContainerStaticState S cval env blocks ==>
   source_lfpContainerStaticState S cval out blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_CONTAINER_STATIC_RETAINED THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS]);;
let SOURCE_BLOCK_TABLES_HISTORY_RECORDS = prove
 (`!entries S cval p fe out blocks.
   source_containerRecursorHistoryState S cval(source_flattenEnv fe) /\
   source_lfpContainerSupportedState S(source_flattenEnv fe)cval blocks /\
   source_lfpContainerStaticState S cval(source_flattenEnv fe)blocks /\
   source_checkBlockTables p entries fe=INR out ==>
   source_containerRecursorHistoryState S cval(source_flattenEnv out) /\
   source_lfpContainerSupportedState S(source_flattenEnv out)cval blocks /\
   source_lfpContainerStaticState S cval(source_flattenEnv out)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`entries:(source_member_shape#(constant_val#num)list#(klevel list)list)list`;
    `p:source_block_shape`;`fe:source_full_env`;`out:source_full_env`]SOURCE_BLOCK_TABLES_GROWTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_RECURSOR_HISTORY_TABLE_GROWTH THEN
    EXISTS_TAC `source_flattenEnv fe` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CONTAINER_SUPPORTED_TABLE_GROWTH THEN
    EXISTS_TAC `source_flattenEnv fe` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CONTAINER_STATIC_TABLE_CONSTANTS THEN
    EXISTS_TAC `source_flattenEnv fe` THEN ASM_REWRITE_TAC[]]);;
let source_projection_table_history_records_theorems=[
 "SOURCE_POS_EXPANSION_SAME_CONSTANTS",SOURCE_POS_EXPANSION_SAME_CONSTANTS;
 "SOURCE_CONTAINER_RECURSOR_HISTORY_TABLE_GROWTH",SOURCE_CONTAINER_RECURSOR_HISTORY_TABLE_GROWTH;
 "SOURCE_CONTAINER_SUPPORTED_TABLE_GROWTH",SOURCE_CONTAINER_SUPPORTED_TABLE_GROWTH;
 "SOURCE_CONTAINER_STATIC_TABLE_CONSTANTS",SOURCE_CONTAINER_STATIC_TABLE_CONSTANTS;
 "SOURCE_BLOCK_TABLES_HISTORY_RECORDS",SOURCE_BLOCK_TABLES_HISTORY_RECORDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE HISTORY RECORDS VERIFIED] %s\n%!" name)source_projection_table_history_records_theorems;;
