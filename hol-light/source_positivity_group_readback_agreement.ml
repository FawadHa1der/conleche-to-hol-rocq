(* Extending an actual source group changes only its new hole slots.
   The comparison valuation is the computed restoration itself. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_readback_context;;
open Source_fitted_readback_frame;;
open Source_stored_group_closed_agreement;;
open Source_stored_group_slots;;
open Source_parameter_key_context;;
let SOURCE_POS_GROUP_READBACK_AGREEMENT = prove
 (`!S D env cval phi ctx prog dt target us ds grp vars sigma X.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_lfpKeyContextAt S D env cval phi us ds(source_hiAt ctx(LENGTH prog))vars
    (source_posReadback S cval env phi ctx prog dt target) /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH prog))(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH prog)))sigma(source_posReadback S cval env phi ctx prog dt target) ==>
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds grp)))
    (source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds grp))))
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH prog))ds sigma)X grp)sigma)
    (source_posReadback S cval env phi ctx(source_posGroupStack ctx prog us ds grp)dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi us ds(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))vars
    (source_posReadback S cval env phi ctx prog dt target)`) THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
   `dt:num`;`target:num->V`;`us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`]SOURCE_LFP_FITTED_READBACK_FRAME) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_POS_READBACK] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_POS_GROUP_STACK;GSYM SOURCE_POS_READBACK] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_READBACK;SOURCE_POS_GROUP_STACK_HI] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_POS_READBACK] THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`Level_substFn phi(source_lfpLparams D)us`;
   `source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds`;
   `grp:(kname#kexpr)list`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
   `sigma:num->V`;`source_posReadback S cval env phi ctx prog dt target`;`X:num->V`;
   `source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds
       (source_posReadback S cval env phi ctx prog dt target))`]SOURCE_LFP_GROUP_CLOSED_AGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_HI_AT;GSYM ADD_ASSOC;LE_ADD];
   REWRITE_TAC[SOURCE_LFP_GROUP_FRAME]]);;
let source_positivity_group_readback_agreement_theorems=[
 "SOURCE_POS_GROUP_READBACK_AGREEMENT",SOURCE_POS_GROUP_READBACK_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP READBACK AGREEMENT VERIFIED] %s\n%!" name)source_positivity_group_readback_agreement_theorems;;
