(* Concrete support of the complete accepted forest transports each
   true frame through installation, including independently checked seeds. *)
open Con_leche;;
open Source_positivity_certified_support;;
open Source_positivity_forest_resolution;;
open Source_positivity_stack_resolution;;
open Source_positivity_resolution_inputs;;
open Source_positivity_owner_domain;;
open Source_positivity_admissible_values;;
open Source_positivity_tree;;
let SOURCE_POS_SUPPORTED_TRUE_FRAME_RETAINED = prove
 (`!S cval env next out phi ctx roots rows initial dt target b.
   source_retainedNames cval env next out /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   source_posForestSupport env ctx roots /\
   rows=source_posAnnotateForest roots 1 0 /\ b<1+LENGTH(source_posForest roots) ==>
   source_posTrueFrame S next out phi ctx rows initial dt target b=
   source_posTrueFrame S cval env phi ctx rows initial dt target b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `b=0` THENL
   [ASM_REWRITE_TAC[SOURCE_POS_TRUE_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `1<=b` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_posIndexedNode rows b)(source_posForest roots)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `rows=source_posAnnotateForest roots 1 0`] THEN
    MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ASSUME `source_posForestSupport env ctx roots`) THEN
  REWRITE_TAC[SOURCE_POS_FOREST_SUPPORT] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_POS_RESOLVED_TRUE_FRAME_RETAINED THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[SOURCE_POS_ANCESTOR;ASSUME `~(b=0)`] THEN
    MP_TAC(MATCH_MP(BETA_RULE(SPEC `source_posIndexedNode rows b`(GEN_REWRITE_RULE I [GSYM ALL_MEM]
     (ASSUME `ALL(\t. ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
       ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAnc t))(source_posForest roots)`))))
     (ASSUME `MEM(source_posIndexedNode rows b)(source_posForest roots)`)) THEN DISCH_THEN ACCEPT_TAC;
    MP_TAC(MATCH_MP(SPEC `source_posIndexedNode rows b`(REWRITE_RULE[GSYM ALL_MEM]
     (ASSUME `ALL(source_posKeyResolved env)(source_posForest roots)`)))
     (ASSUME `MEM(source_posIndexedNode rows b)(source_posForest roots)`)) THEN
    REWRITE_TAC[SOURCE_POS_KEY_RESOLVED] THEN MESON_TAC[]]);;
let source_positivity_supported_frame_transport_theorems=[
 "SOURCE_POS_SUPPORTED_TRUE_FRAME_RETAINED",SOURCE_POS_SUPPORTED_TRUE_FRAME_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SUPPORTED FRAME TRANSPORT VERIFIED] %s\n%!" name)source_positivity_supported_frame_transport_theorems;;
