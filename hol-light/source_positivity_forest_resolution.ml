(* Resolved recorded keys propagate through the concrete ancestor stacks;
   cached nodes reset to the empty stack exactly as execution records. *)
open Con_leche;;
open Source_positivity_stack_resolution;;
open Source_positivity_resolution_inputs;;
open Source_positivity_derivation_resolution;;
open Source_positivity_group_name_resolution;;
open Source_positivity_stack_induction;;
open Source_positivity_node_frames;;
open Source_positivity_node_structure;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_tree;;
let SOURCE_POS_FOREST_STACK_RESOLVED = prove
 (`!r env ctx roots.
   source_ctxFind ctx=Env_find env /\ ALL(\t. source_posOcc t=[])roots /\
   ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   ALL(source_posInstNode ctx)(source_posForest roots) /\
   ALL(source_posKeyResolved env)(source_posForest roots) ==>
   ALL(\t. ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAnc t))(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`;
   `\prog:source_nest_hole list. ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))prog`]SOURCE_POS_ROOT_STACK_INDUCTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[ALL];
      X_GEN_TAC `t:source_pos_tree` THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_POS_GROUP_STACK_RESOLVED THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`source_posAnc t`;`source_keyLevels(source_posKey t)`;
         `source_keyArgs(source_posKey t)`;`source_posGroup t`]SOURCE_POS_GROUP_NAMES_RESOLVED) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
          MP_TAC(MATCH_MP(SPEC `t:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]
           (ASSUME `ALL(source_posInstNode ctx)(source_posForest roots)`)))(ASSUME `MEM t(source_posForest roots)`)) THEN
          REWRITE_TAC[SOURCE_POS_INST_NODE] THEN DISCH_THEN ACCEPT_TAC;
          DISCH_THEN ACCEPT_TAC];
        MP_TAC(MATCH_MP(SPEC `t:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]
         (ASSUME `ALL(source_posKeyResolved env)(source_posForest roots)`)))(ASSUME `MEM t(source_posForest roots)`)) THEN
        REWRITE_TAC[SOURCE_POS_KEY_RESOLVED] THEN MESON_TAC[]]];
    DISCH_THEN ACCEPT_TAC]);;
let SOURCE_POS_ROOT_DERIV_RESOLVED = prove
 (`!r env ctx j roots.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   source_posInstDeriv r env ctx j roots /\ source_posInputResolved env j /\ source_posJOcc ctx j=[] ==>
   ALL(source_posKeyResolved env)(source_posForest roots) /\
   ALL(\t. ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAnc t))(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`j:source_pos_judgement`;`roots:source_pos_tree list`]
   SOURCE_POS_INST_DERIV_KEYS_RESOLVED) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_posDeriv r env ctx j roots` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_INST_DERIV_FORGET THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\t. source_posOcc t=[])(roots:source_pos_tree list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`j:source_pos_judgement`;`roots:source_pos_tree list`]
     SOURCE_POS_DERIV_TOP) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posNodeFrame r env ctx)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`j:source_pos_judgement`;`roots:source_pos_tree list`]
     SOURCE_POS_DERIV_NODE_FRAMES) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posInstNode ctx)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`j:source_pos_judgement`;`roots:source_pos_tree list`]
     SOURCE_POS_INST_DERIV_NODES) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`]SOURCE_POS_FOREST_STACK_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_forest_resolution_theorems=[
 "SOURCE_POS_FOREST_STACK_RESOLVED",SOURCE_POS_FOREST_STACK_RESOLVED;
 "SOURCE_POS_ROOT_DERIV_RESOLVED",SOURCE_POS_ROOT_DERIV_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FOREST RESOLUTION VERIFIED] %s\n%!" name)source_positivity_forest_resolution_theorems;;
