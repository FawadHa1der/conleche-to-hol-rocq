(* The actual executed comparison and caller tag survive historical-to-
   installed reading transport. Compatibility changes only through the
   concrete parameter vector and selected true frame, both proved equal. *)
open Con_leche;;
open Source_positivity_stack_resolution;;
open Source_stored_retained_parameters;;
open Source_positivity_graph_relation;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
let SOURCE_POS_CHECKED_TAG_RETAINED = prove
 (`!S cval env next out phi ctx rows initial dt target b blocks current g rd rho prefix
   data levels member r compareEnv p tys majors m idx y u.
   source_retainedNames cval env next out /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAncestor rows b) /\
   ALL(source_constsResolve env)(source_keyArgs(source_posKey(source_posIndexedNode rows b))) /\
   (!c. c<LENGTH(source_readClasses rd) ==>
    ALL(source_constsResolve env)(source_majorArgs(source_storedClassMajor g rd c))) ==>
   (source_posCheckedClassTag S next out phi ctx blocks current rows initial dt target
     (LENGTH(source_readClasses rd))data levels(source_storedClassParams S next out phi rho prefix g rd)member
     r compareEnv p tys majors b m idx y u <=>
    source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target
     (LENGTH(source_readClasses rd))data levels(source_storedClassParams S cval env phi rho prefix g rd)member
     r compareEnv p tys majors b m idx y u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;
   `out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `initial:num->V`;`dt:num`;`target:num->V`;`b:num`]SOURCE_POS_RESOLVED_TRUE_FRAME_RETAINED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `!c. c<LENGTH(source_readClasses rd) ==>
   source_storedClassParams S next out phi rho prefix g rd c=source_storedClassParams S cval env phi rho prefix g rd c`
   ASSUME_TAC THENL
   [X_GEN_TAC `c:num` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STORED_CLASS_PARAMS_RETAINED THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(SPEC `c:num`(ASSUME `!c. c<LENGTH(source_readClasses rd) ==>
     ALL(source_constsResolve env)(source_majorArgs(source_storedClassMajor g rd c))`)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_CHECKED_CLASS_TAG;SOURCE_CHECKED_CLASS_TAG;SOURCE_CLASS_COMPATIBLE] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN (DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num` THEN
  MP_TAC(SPEC `c:num`(ASSUME `!c. c<LENGTH(source_readClasses rd) ==>
   source_storedClassParams S next out phi rho prefix g rd c=source_storedClassParams S cval env phi rho prefix g rd c`)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;
let source_positivity_retained_tag_theorems=["SOURCE_POS_CHECKED_TAG_RETAINED",SOURCE_POS_CHECKED_TAG_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RETAINED TAG VERIFIED] %s\n%!" name)source_positivity_retained_tag_theorems;;
