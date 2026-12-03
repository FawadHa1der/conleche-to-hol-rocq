(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_expansion_forest_contexts;;
open Source_anyfuel_prefix;;

let SOURCE_ANYFUEL_POS_EXPANSION_PRIOR_CONTEXTS = prove
 (`!S env cval phi mode anyFuel blocks current ctx tbl base roots.
   GradedEnvModel S env cval /\ (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_ctxFind ctx=Env_find env /\
   source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\
   ALL(source_posPositiveContainerKey ctx)(source_posForest roots) ==>
   !t. MEM t(source_posForest roots) ==>
    ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
     (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
     (!rho. GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi rho ==>
      source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
       (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`]SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(LABEL_TAC "selected")] THEN
  X_GEN_TAC `t:source_pos_tree` THEN DISCH_TAC THEN
  REMOVE_THEN "selected"(MP_TAC o SPEC `t:source_pos_tree`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  EXISTS_TAC `source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_positivity_expansion_prior_contexts_theorems=[
 "SOURCE_ANYFUEL_POS_EXPANSION_PRIOR_CONTEXTS",SOURCE_ANYFUEL_POS_EXPANSION_PRIOR_CONTEXTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_expansion_prior_contexts_theorems;;
