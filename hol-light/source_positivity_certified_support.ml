(* Concatenated accepted forests carry per-node execution certificates.
   Their root keys therefore suffice to recover all descendant name and
   container-query support, without a fictitious single root derivation. *)
open Con_leche;;
open Source_positivity_reconstructed_instantiation;;
open Source_positivity_forest_resolution;;
open Source_positivity_resolution_inputs;;
open Source_positivity_derivation_resolution;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_container_positive;;
open Source_positivity_forest_members;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_node_frames;;
open Source_positivity_tree;;
open Source_positivity_group_name_resolution;;
let SOURCE_POS_NODES_ALL = prove
 (`!P t. ALL P(source_posNodes t) <=> P t /\ ALL P(source_posForest(source_posKids t))`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `t:source_pos_tree`(CONJUNCT1(cases "source_pos_tree"))) THEN
  REWRITE_TAC[SOURCE_POS_NODES;SOURCE_POS_KIDS;ALL]);;
let SOURCE_POS_FOREST_ALL = prove
 (`!roots P. ALL P(source_posForest roots) <=> ALL(\t. ALL P(source_posNodes t))roots`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_POS_NODES;ALL_APPEND;ALL] THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_CERTIFIED_KEYS_RESOLVED = prove
 (`!r env ctx tbl roots.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   source_posInstCertifiedForest r env ctx tbl roots /\ ALL(source_posKeyResolved env)roots ==>
   ALL(source_posKeyResolved env)(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [SOURCE_POS_FOREST_ALL] THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `t:source_pos_tree` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_NODES_ALL] THEN
  SUBGOAL_THEN `source_posKeyResolved env t` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `roots:source_pos_tree list`;`t:source_pos_tree`]SOURCE_POS_CERTIFIED_NODE_INST_FRAME) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_POS_FOREST_ROOT THEN FIRST_ASSUM ACCEPT_TAC];DISCH_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `SourcePosFrame(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)`;
   `source_posKids t`]SOURCE_POS_INST_DERIV_KEYS_RESOLVED) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[SOURCE_POS_INPUT_RESOLVED] THEN
   MP_TAC(ASSUME `source_posKeyResolved env t`) THEN REWRITE_TAC[SOURCE_POS_KEY_RESOLVED] THEN SIMP_TAC[];
   DISCH_THEN ACCEPT_TAC]);;
let SOURCE_POS_CERTIFIED_FOREST_RESOLVED = prove
 (`!r env ctx tbl roots.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   source_posInstCertifiedForest r env ctx tbl roots /\ ALL(source_posKeyResolved env)roots ==>
   ALL(source_posKeyResolved env)(source_posForest roots) /\
   ALL(\t. ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAnc t))(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `roots:source_pos_tree list`]SOURCE_POS_CERTIFIED_KEYS_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ASSUME `source_posInstCertifiedForest r env ctx tbl roots`) THEN
  REWRITE_TAC[SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`]
   SOURCE_POS_FOREST_STACK_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_POS_ROOT_POSITIVE_FOREST = prove
 (`!r env ctx roots.
   ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   ALL(source_posPositiveContainerKey ctx)roots ==>
   ALL(source_posPositiveContainerKey ctx)(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [SOURCE_POS_FOREST_ALL] THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `t:source_pos_tree` THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_POS_NODES_ALL] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodeFrame r env ctx t` MP_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_POS_FOREST_ROOT];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[SOURCE_POS_NODE_FRAME])] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `SourcePosFrame(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)`;
   `source_posKids t`]SOURCE_POS_DERIV_POSITIVE_CONTAINER_KEYS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_POS_CERTIFIED_NODE_NAME = prove
 (`!r env ctx tbl roots t.
   source_ctxFind ctx=Env_find env /\ source_posInstCertifiedForest r env ctx tbl roots /\
   MEM t(source_posForest roots) ==> source_resolved env(source_keyName(source_posKey t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_posInstCertifiedForest r env ctx tbl roots`) THEN
  REWRITE_TAC[SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posNodeFrame r env ctx t /\ source_posInstNode ctx t` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`source_posAnc t`;`source_keyLevels(source_posKey t)`;
    `source_keyArgs(source_posKey t)`;`source_posGroup t`]SOURCE_POS_GROUP_NAMES_RESOLVED) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ASSUME `source_posInstNode ctx t`) THEN REWRITE_TAC[SOURCE_POS_INST_NODE] THEN DISCH_THEN ACCEPT_TAC];
   MP_TAC(ASSUME `source_posNodeFrame r env ctx t`) THEN REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN
   MESON_TAC[ALL_MEM]]);;
let SOURCE_POS_FOREST_SUPPORT = new_definition
 `source_posForestSupport env ctx roots <=>
   ALL(source_posKeyResolved env)(source_posForest roots) /\
   ALL(\t. ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAnc t))(source_posForest roots) /\
   ALL(source_posPositiveContainerKey ctx)(source_posForest roots)`;;
let SOURCE_POS_CERTIFIED_FOREST_SUPPORT = prove
 (`!r env ctx tbl roots.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   source_posInstCertifiedForest r env ctx tbl roots /\ ALL(source_posKeyResolved env)roots /\
   ALL(source_posPositiveContainerKey ctx)roots ==> source_posForestSupport env ctx roots`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `roots:source_pos_tree list`]SOURCE_POS_CERTIFIED_FOREST_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REWRITE_TAC[SOURCE_POS_FOREST_SUPPORT] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_POS_ROOT_POSITIVE_FOREST THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`] THEN
  CONJ_TAC THENL
   [MP_TAC(ASSUME `source_posInstCertifiedForest r env ctx tbl roots`) THEN
    REWRITE_TAC[SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;
let source_positivity_certified_support_theorems=[
 "SOURCE_POS_NODES_ALL",SOURCE_POS_NODES_ALL;
 "SOURCE_POS_FOREST_ALL",SOURCE_POS_FOREST_ALL;
 "SOURCE_POS_CERTIFIED_KEYS_RESOLVED",SOURCE_POS_CERTIFIED_KEYS_RESOLVED;
 "SOURCE_POS_CERTIFIED_FOREST_RESOLVED",SOURCE_POS_CERTIFIED_FOREST_RESOLVED;
 "SOURCE_POS_ROOT_POSITIVE_FOREST",SOURCE_POS_ROOT_POSITIVE_FOREST;
 "SOURCE_POS_CERTIFIED_NODE_NAME",SOURCE_POS_CERTIFIED_NODE_NAME;
 "SOURCE_POS_CERTIFIED_FOREST_SUPPORT",SOURCE_POS_CERTIFIED_FOREST_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CERTIFIED SUPPORT VERIFIED] %s\n%!" name)source_positivity_certified_support_theorems;;
