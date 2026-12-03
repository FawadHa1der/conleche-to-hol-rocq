(* The literal rule-bearing recursor fold adds no former or constructor.
   Freshness preserves the exact filtered constructor input, including the
   native zero-parameter branch of positivity expansion. *)
open Con_leche;;
open Source_noncontainer_retention;;
open Source_rec_value_model;;
open Source_rec_store;;
let SOURCE_RECS_CONTAINER_EXPANSION_SCOPE = prove
 (`!rows find p i env blocks roots.
   source_posExpansionScope env blocks roots /\
   source_formersFresh env(MAP FST rows) ==>
   source_posExpansionScope(source_consBlockRecsT find p i rows env)blocks roots`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP] THEN STRIP_TAC THEN
  ABBREV_TAC `ci=CIRec(FST(h:constant_val#source_target_major#kexpr list))
    (source_majorIdxAt p i)(source_rulePrefixAt p i)
    (source_tgtStoredRules find(FST h)(source_rulePrefixAt p i)(FST(SND h))(SND(SND h)))` THEN
  ABBREV_TAC `next=MK_env(CONS ci(env_consts env))(env_tables env)` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#source_target_major#kexpr list)))=NONE /\
    source_formersFresh next(MAP FST(t:(constant_val#source_target_major#kexpr list)list))`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"ci"] THEN
    MATCH_MP_TAC SOURCE_FRESH_CONSTANT_TAIL THEN ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_posExpansionScope next blocks roots` ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN MATCH_MP_TAC SOURCE_NONCONTAINER_EXPANSION_SCOPE THEN
    EXPAND_TAC "ci" THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[
    `find:kname->constant_info option`;`p:source_block_shape`;`SUC i`;`next:kenv`;
    `blocks:source_lfp_datum list`;`roots:kname list`]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC["next";"ci"] THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T]);;
let source_rec_container_scope_theorems=[
 "SOURCE_RECS_CONTAINER_EXPANSION_SCOPE",SOURCE_RECS_CONTAINER_EXPANSION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC CONTAINER SCOPE VERIFIED] %s\n%!" name)source_rec_container_scope_theorems;;
