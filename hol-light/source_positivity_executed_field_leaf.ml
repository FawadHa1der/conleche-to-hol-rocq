(* Executed K.53 and the complete emitted valuation select a typed raw
   positivity leaf. Restoration and field frames are derived internally. *)
open Con_leche;;
open Source_positivity_selected_generated_leaf;;
open Source_positivity_selected_field_frame;;
open Source_target_k53_shape;;
open Source_k53_leaf_arity;;
open Source_class_fields;;
open Source_checked_return_prefix;;
open Source_canonical_return_head;;
open Source_block_telescope;;
open Source_former_parameters;;
let SOURCE_POS_EXECUTED_FIELD_LEAF = prove
 (`!S cval env phi r ctx prog base n cur ks nds body roots rho fields i nf value fd target reference
    k walked tele leafR field ys result args genEnv p tys mc.
   source_posDeriv r env ctx(SourcePosTele prog base n 0 cur ks nds body)roots /\
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   source_framedTypeAt S cval env phi rho base cur /\
   source_spineFit S cval env phi rho(source_readFields base nds)fields /\
   source_nthOption nds i=SOME nf /\ source_nthOption fields i=SOME value /\
   base=source_hiAt ctx(LENGTH prog) /\ source_nestStackClosed prog /\ source_nestStackRange ctx prog /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=fd /\
   reference=source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)base fd target /\
   source_agreeOff(source_closedHoles base(source_ctxNumParams ctx)base)reference rho /\
   source_stripPis k walked=SOME(tele,leafR) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
    (source_fieldOpenImages(source_nestHoleImg ctx prog)base fd)nf) /\
   source_targetK53 r genEnv p tys mc tele leafR field=INR T /\ source_memberNames p=source_ctxNames ctx /\
   source_openPisAtFvars k walked(fd+LENGTH(fields:V list))=SOME(ys,result) /\
   source_spineFit S cval env phi(source_consValues fields target)
    (source_readFields(fd+LENGTH fields)(MAP source_fvarTypeD ys))args ==>
   ?raw leaf.
    source_posOpenedPath r env ctx prog(base+i)raw nf k leaf /\
    source_posScopedPath ctx prog(base+i)nf((base+i)+k)leaf /\
    source_posFieldLeaf ctx prog leaf roots /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
    source_framedTypeAt S cval env phi
     (source_consValues args(source_consValues(source_take i fields)rho))((base+i)+k)leaf /\
    st_mem S(spine_apps S value args)
     (interp S cval env(source_readAt((base+i)+k)leaf)phi
      (source_consValues args(source_consValues(source_take i fields)rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<=LENGTH(fields:V list)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption(fields:V list)i=SOME value`) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[LT_IMP_LE];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:num`;`fd:num`;`target:num->V`;
   `reference:num->V`;`rho:num->V`;`fields:V list`;`i:num`;`args:V list`]SOURCE_POS_SELECTED_FIELD_FRAME) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
   `tele:kexpr list`;`leafR:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `us:klevel list`
   (X_CHOOSE_THEN `usM:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)0 0
   (mkAppN(EConst name us)(APPEND params(source_drop(source_majorNumParams mc)(getAppArgs leafR))))` ASSUME_TAC THENL
   [REWRITE_TAC[MKAPPN_APPEND] THEN MATCH_MP_TAC SOURCE_NAMED_OCC_APPLY THEN
    REWRITE_TAC[GSYM(ASSUME `source_memberNames p=source_ctxNames ctx`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:num`;`n:num`;`cur:kexpr`;`ks:source_nest_kind list`;
   `nds:kexpr list`;`body:kexpr`;`roots:source_pos_tree list`;`rho:num->V`;`fields:V list`;`i:num`;`nf:kexpr`;
   `value:V`;`source_consValues(source_take i(fields:V list))rho`;`base:num`;`fd:num`;`base+i`;
   `fd+LENGTH(fields:V list)`;`k:num`;`walked:kexpr`;`tele:kexpr list`;`leafR:kexpr`;`field:kexpr`;
   `mkAppN(EConst name us)(APPEND params(source_drop(source_majorNumParams mc)(getAppArgs leafR)))`;
   `name:kname`;`us:klevel list`;`ys:kexpr list`;`result:kexpr`;
   `source_consValues(source_take i(fields:V list))reference`;`source_consValues fields(target:num->V)`;`args:V list`]
   SOURCE_POS_SELECTED_GENERATED_LEAF) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[LE_REFL;LE_ADD;SOURCE_MKAPPN_HEAD;getAppFn] THEN
    FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[
     ASSUME `base=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
     ASSUME `reference=source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)base fd target`]th));
    DISCH_THEN ACCEPT_TAC]);;
let source_positivity_executed_field_leaf_theorems=["SOURCE_POS_EXECUTED_FIELD_LEAF",SOURCE_POS_EXECUTED_FIELD_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXECUTED FIELD LEAF VERIFIED] %s\n%!" name)source_positivity_executed_field_leaf_theorems;;
