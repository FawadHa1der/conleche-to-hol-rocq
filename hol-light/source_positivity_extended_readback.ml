(* Concrete forest provenance derives all restored ancestor images in an
   extended generated valuation from the original stored readback frame. *)
open Con_leche;;
open Source_positivity_forest_stack_range;;
open Source_positivity_readback_context;;
open Source_readback_extended_images;;
open Source_nested_image_closure;;
open Source_restored_range;;
let SOURCE_POS_EXTENDED_READBACK_IMAGES = prove
 (`!S cval env phi r normalEnv ctx roots node dt target xs.
   ALL(\t. source_posOcc t=[])roots /\ ALL(source_posNodeFrame r normalEnv ctx)(source_posForest roots) /\
   MEM node(source_posForest roots) /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=dt ==>
   source_partialImages S cval env phi(source_nestHoleImg ctx(source_posAnc node))
    (source_hiAt ctx(LENGTH(source_posAnc node)))(dt+LENGTH(xs:V list))
    (source_posReadback S cval env phi ctx(source_posAnc node)dt target)(source_consValues xs target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestStackRange ctx(source_posAnc node)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`]
     SOURCE_POS_FOREST_STACK_RANGE) THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `node:source_pos_tree`) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestStackClosed(source_posAnc node)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`]
     SOURCE_POS_FOREST_STACK_CLOSED) THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `node:source_pos_tree`) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\
   ALL(\a. source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_READBACK] THEN MATCH_MP_TAC SOURCE_READBACK_EXTENDED_IMAGES THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTORE_RANGE_MONO THEN EXISTS_TAC `source_ctxNumParams ctx` THEN
    CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NEST_HOLE_RESTORE_RANGE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     FIRST_ASSUM ACCEPT_TAC];
    MP_TAC(SPECL[`source_posAnc node`;`ctx:source_nest_ctx`]SOURCE_NEST_HOLE_IMG_BVAR_CLOSED) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]]]);;
let source_positivity_extended_readback_theorems=["SOURCE_POS_EXTENDED_READBACK_IMAGES",SOURCE_POS_EXTENDED_READBACK_IMAGES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXTENDED READBACK VERIFIED] %s\n%!" name)source_positivity_extended_readback_theorems;;
