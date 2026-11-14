(* Generated recursor stores and whole projection tables preserve the
   constructor references already established by the accepted constructor pass. *)
open Con_leche;;
open Source_eta_names;;
let SOURCE_RECS_ETA_NAMES = prove
 (`!rows find support env p i. source_etaNames support env ==>
   source_etaNames support(source_consBlockRecsT find p i rows env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_ETA_NAMES_NONIND THEN
  ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_GEN_REC_ETA_NAMES = prove
 (`!r env p nested params tbl rd ms cvs block out i. source_etaNames env env /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   source_etaNames(source_consBlockRecsT(Env_find env)p i out env)(source_consBlockRecsT(Env_find env)p i out env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECS_ETA_NAMES THEN
  MATCH_MP_TAC SOURCE_ETA_NAMES_GROW THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_GEN_REC_LOOKUP_GROWTH]);;
let SOURCE_SELF_ETA_NAMES_SAME_CONSTS = prove
 (`!env out. env_consts env=env_consts out ==> (source_etaNames env env <=> source_etaNames out out)`,
  MESON_TAC[SOURCE_LOOKUP_GROWTH_SAME_CONSTS;SOURCE_ETA_NAMES_SAME_CONSTS;SOURCE_ETA_NAMES_GROW]);;
let SOURCE_FULL_ETA_NAMES_SET_CONSTS = prove
 (`!env fe. source_etaNames(source_flattenEnv(source_fullSetConsts(env_consts env)fe))
   (source_flattenEnv(source_fullSetConsts(env_consts env)fe)) <=> source_etaNames env env`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_SELF_ETA_NAMES_SAME_CONSTS THEN REWRITE_TAC[SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let SOURCE_BLOCK_TABLES_ETA_NAMES = prove
 (`!entries p fe out. source_etaNames(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkBlockTables p entries fe=INR out ==>
   source_etaNames(source_flattenEnv out)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS];
    ASM_MESON_TAC[SOURCE_SELF_ETA_NAMES_SAME_CONSTS]]);;
let source_eta_names_tail_theorems=[
 "SOURCE_RECS_ETA_NAMES",SOURCE_RECS_ETA_NAMES;
 "SOURCE_GEN_REC_ETA_NAMES",SOURCE_GEN_REC_ETA_NAMES;
 "SOURCE_SELF_ETA_NAMES_SAME_CONSTS",SOURCE_SELF_ETA_NAMES_SAME_CONSTS;
 "SOURCE_FULL_ETA_NAMES_SET_CONSTS",SOURCE_FULL_ETA_NAMES_SET_CONSTS;
 "SOURCE_BLOCK_TABLES_ETA_NAMES",SOURCE_BLOCK_TABLES_ETA_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES TAIL VERIFIED] %s\n%!" name)source_eta_names_tail_theorems;;
