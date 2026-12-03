(* Executed outside-class seeds and their selected finite certificates
   retain positive container queries and all historical argument names. *)
open Con_leche;;
open Source_positivity_certified_support;;
open Source_positivity_resolution_inputs;;
open Source_positivity_container_positive;;
open Source_positivity_forest_members;;
open Source_container_lookup_scope;;
let SOURCE_POS_SEED_FOREST_ROOT_SUPPORT = prove
 (`!r env ctx tbl seeds f.
   source_ctxFind ctx=Env_find env /\
   source_posInstCertifiedForest r env ctx tbl(MAP f seeds) /\
   (!seed. MEM seed seeds ==> source_posKey(f seed)=FST seed) /\
   ALL(\seed. ALL(source_constsResolve env)(source_keyArgs(FST seed)))seeds /\
   ALL(\seed. 0<SND seed /\ LENGTH(source_keyArgs(FST seed))=SND seed /\
    ?cs. source_targetCtorsOf env(source_keyName(FST seed))=SOME(SND seed,cs))seeds ==>
   ALL(source_posKeyResolved env)(MAP f seeds) /\
   ALL(source_posPositiveContainerKey ctx)(MAP f seeds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ALL_MAP;o_DEF] THEN CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `seed:source_nest_key#num` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `source_resolved env(source_keyName(source_posKey(f(seed:source_nest_key#num))))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_POS_CERTIFIED_NODE_NAME THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
       `MAP(f:(source_nest_key#num)->source_pos_tree)seeds`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC SOURCE_POS_FOREST_ROOT THEN REWRITE_TAC[MEM_MAP] THEN
      EXISTS_TAC `seed:source_nest_key#num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_POS_KEY_RESOLVED] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    SUBGOAL_THEN `0<SND(seed:source_nest_key#num) /\ LENGTH(source_keyArgs(FST seed))=SND seed /\
      ?cs. source_targetCtorsOf env(source_keyName(FST seed))=SOME(SND seed,cs)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_POS_POSITIVE_CONTAINER_KEY] THEN
    EXISTS_TAC `cs:(constant_val#num)list` THEN
    ASM_SIMP_TAC[SOURCE_NEST_CONTAINER_TARGET]]);;
let source_positivity_seed_forest_support_theorems=[
 "SOURCE_POS_SEED_FOREST_ROOT_SUPPORT",SOURCE_POS_SEED_FOREST_ROOT_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SEED FOREST SUPPORT VERIFIED] %s\n%!" name)source_positivity_seed_forest_support_theorems;;
