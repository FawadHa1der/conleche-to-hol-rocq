(* The complete emitted field and argument valuation determines both
   restoration frames. Candidate values may differ at every hole slot. *)
open Con_leche;;
open Source_selected_field_images;;
open Source_nest_readback;;
open Source_nested_image_closure;;
open Source_restored_range;;
open Source_readback_extended_images;;
open Source_field_open_frame;;
open Source_field_open_images;;
open Source_candidate_hole_prefix;;
open Source_former_parameters;;
let SOURCE_POS_SELECTED_FIELD_FRAME = prove
 (`!S cval env phi ctx prog base fd target reference rho fields i args.
   let f=source_fieldOpenImages(source_nestHoleImg ctx prog)base fd in
   base=source_hiAt ctx(LENGTH prog) /\ source_nestStackClosed prog /\ source_nestStackRange ctx prog /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=fd /\
   reference=source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)base fd target /\
   source_agreeOff(source_closedHoles base(source_ctxNumParams ctx)base)reference rho /\ i<=LENGTH(fields:V list) ==>
   (!j h. source_nestHoleImg ctx prog j=SOME h ==> source_bvarBound h=0) /\
   source_partialImages S cval env phi f(base+i)(fd+LENGTH fields)
    (source_consValues(source_take i fields)reference)(source_consValues fields target) /\
   source_restoreRange(base+i)(fd+LENGTH fields)f /\
   source_agreeOff(source_closedHoles(base+i)(source_ctxNumParams ctx)base)
    (source_consValues(source_take i fields)reference)(source_consValues(source_take i fields)rho) /\
   source_partialImages S cval env phi(source_fieldOpenImages f(base+i)(fd+LENGTH fields))
    ((base+i)+LENGTH(args:V list))((fd+LENGTH fields)+LENGTH args)
    (source_consValues args(source_consValues(source_take i fields)reference))
    (source_consValues args(source_consValues fields target)) /\
   source_agreeOff(source_closedHoles((base+i)+LENGTH args)(source_ctxNumParams ctx)base)
    (source_consValues args(source_consValues(source_take i fields)reference))
    (source_consValues args(source_consValues(source_take i fields)rho))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!j h. source_nestHoleImg ctx prog j=SOME h ==> source_bvarBound h=0` ASSUME_TAC THENL
   [MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`]SOURCE_NEST_HOLE_IMG_BVAR_CLOSED) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_partialImages S cval env phi(source_nestHoleImg ctx prog)base fd reference target` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `reference=source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)base fd target`] THEN
    MATCH_MP_TAC SOURCE_NEST_READBACK_IMAGES THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_restoreRange base fd(source_nestHoleImg ctx prog)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTORE_RANGE_MONO THEN EXISTS_TAC `source_ctxNumParams ctx` THEN CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `base=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
      MATCH_MP_TAC SOURCE_NEST_HOLE_RESTORE_RANGE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_take i(fields:V list))=i` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_partialImages S cval env phi(source_fieldOpenImages(source_nestHoleImg ctx prog)base fd)
    (base+i)(fd+LENGTH fields)(source_consValues(source_take i fields)reference)(source_consValues fields target)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SELECTED_FIELD_PARTIAL_IMAGES THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_restoreRange(base+i)(fd+LENGTH(fields:V list))(source_fieldOpenImages(source_nestHoleImg ctx prog)base fd)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTORE_RANGE_MONO THEN EXISTS_TAC `fd+i` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_FIELD_OPEN_RESTORE_RANGE THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[LE_ADD_LCANCEL]];ALL_TAC] THEN
  SUBGOAL_THEN `source_agreeOff(source_closedHoles(base+i)(source_ctxNumParams ctx)base)
    (source_consValues(source_take i fields)reference)(source_consValues(source_take i fields)rho)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_take i(fields:V list)`;`base:num`;`source_ctxNumParams ctx`;`base:num`;
     `reference:num->V`;`rho:num->V`]SOURCE_CLOSED_HOLES_PREFIX_AGREE) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC[LE_REFL];FIRST_ASSUM ACCEPT_TAC];
     REWRITE_TAC[ASSUME `LENGTH(source_take i(fields:V list))=i`]];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_PARTIAL_IMAGES THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_CLOSED_HOLES_PREFIX_AGREE THEN CONJ_TAC THENL [REWRITE_TAC[LE_ADD];FIRST_ASSUM ACCEPT_TAC]]);;
let source_positivity_selected_field_frame_theorems=["SOURCE_POS_SELECTED_FIELD_FRAME",SOURCE_POS_SELECTED_FIELD_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED FIELD FRAME VERIFIED] %s\n%!" name)source_positivity_selected_field_frame_theorems;;
