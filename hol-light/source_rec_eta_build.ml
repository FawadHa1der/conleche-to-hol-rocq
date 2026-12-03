(* Recursor storage adds no formers. Fresh generated names preserve the
   exact inherited eta construction under the actual graph assignment. *)
open Con_leche;;
open Source_eta_build_family;;
open Source_rec_value_lookup;;
open Source_rec_store;;
open Source_nat_growth;;
open Source_declaration_checks;;
open Source_graph_rec_assignment;;
open Source_resolution_lookup_growth;;
open Source_resolution_reading;;
open Source_projection_types;;
let SOURCE_RECS_INDUCTIVE_LOOKUP_OLD = prove
 (`!rows find p i env tn former caps.
   Env_find(source_consBlockRecsT find p i rows env)tn=SOME(CIIndAll former caps) ==>
   Env_find env tn=SOME(CIIndAll former caps)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`find:kname->constant_info option`;`p:source_block_shape`;`SUC i`;
    `MK_env(CONS(CIRec(FST h)(source_majorIdxAt p i)(source_rulePrefixAt p i)
      (source_tgtStoredRules find(FST h)(source_rulePrefixAt p i)(FST(SND h))(SND(SND h))))
      (env_consts env))(env_tables env)`;`tn:kname`;`former:constant_val`;`caps:ind_caps`]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";distinctness "constant_info";ENV_FIND]);;
let SOURCE_ETA_BUILD_VALUES_RECS = prove
 (`!rows find p i env cval w S.
   source_etaBuildValues S cval env /\ ALL(\q. Env_find env(cv_name(FST q))=NONE)rows ==>
   source_etaBuildValues S(source_recReadings rows i w cval)(source_consBlockRecsT find p i rows env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_recReadings rows i w cval)(source_consBlockRecsT find p i rows env)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECS_RETAINED_READINGS THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ETA_BUILD_VALUES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_OLD_ETA_BUILD_FAMILY THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RECS_LOOKUP_GROWTH THEN ASM_REWRITE_TAC[SOURCE_LOOKUP_GROWTH];
    MATCH_MP_TAC SOURCE_RECS_INDUCTIVE_LOOKUP_OLD THEN
    MAP_EVERY EXISTS_TAC[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
      `p:source_block_shape`;`i:num`] THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
    MATCH_MP_TAC SOURCE_RESOLVED_CONST_READING THEN ASM_REWRITE_TAC[SOURCE_RESOLVED] THEN
    ASM_MESON_TAC[distinctness "option"]]);;
let SOURCE_ACCEPTED_GRAPH_RECS_ETA_BUILD = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows find.
   source_etaBuildValues S cval env /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows ==>
   source_etaBuildValues S(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find p 0 rows env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GRAPH_REC_READINGS] THEN
  MATCH_MP_TAC SOURCE_ETA_BUILD_VALUES_RECS THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_GEN_REC_FRESH]);;
let source_rec_eta_build_theorems=[
 "SOURCE_RECS_INDUCTIVE_LOOKUP_OLD",SOURCE_RECS_INDUCTIVE_LOOKUP_OLD;
 "SOURCE_ETA_BUILD_VALUES_RECS",SOURCE_ETA_BUILD_VALUES_RECS;
 "SOURCE_ACCEPTED_GRAPH_RECS_ETA_BUILD",SOURCE_ACCEPTED_GRAPH_RECS_ETA_BUILD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC ETA BUILD VERIFIED] %s\n%!" name)source_rec_eta_build_theorems;;
