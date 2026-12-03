(* The actual K.53 field comparison and generator opening select the
   same executed leaf with its complete candidate typing and major value. *)
open Con_leche;;
open Source_positivity_generated_candidate_leaf;;
open Source_positivity_typed_leaf_application;;
open Source_positivity_opened_path;;
open Source_k53_normalized_arguments;;
open Source_field_open_images;;
let SOURCE_POS_GENERATED_TYPED_LEAF = prove
 (`!S cval env phi r ctx prog hi fd d raw nf count leaf roots dt k walked tele leafR field tail n us ys result
    rho target candidate value xs.
   let f=source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd in
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posOpenedPath r env ctx prog d raw nf count leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_framedTypeAt S cval env phi candidate d raw /\ source_hiAt ctx(LENGTH prog)<=hi /\ hi<=d /\
   (!i h. source_nestHoleImg ctx prog i=SOME h ==> source_bvarBound h=0) /\
   source_partialImages S cval env phi f d dt rho target /\ source_restoreRange d dt f /\
   source_stripPis k walked=SOME(tele,leafR) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\
   getAppFn tail=EConst n us /\ source_nestOcc(source_ctxNames ctx)0 0 tail /\
   source_openPisAtFvars k walked dt=SOME(ys,result) /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho candidate /\
   source_spineFit S cval env phi target(source_readFields dt(MAP source_fvarTypeD ys))xs /\
   st_mem S value(interp S cval env(source_readAt d nf)phi candidate) ==>
   count=k /\ source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_framedTypeAt S cval env phi(source_consValues xs candidate)(d+k)leaf /\
   st_mem S(spine_apps S value xs)(interp S cval env(source_readAt(d+k)leaf)phi(source_consValues xs candidate))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `hi:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd)nf)=
   source_eraseFVarTys(source_mkPis tele tail)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posScopedPath ctx prog d nf(d+count)leaf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OPENED_PATH_SCOPED];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`hi:num`;`fd:num`;`d:num`;`nf:kexpr`;`d+count`;`leaf:kexpr`;`roots:source_pos_tree list`;
   `dt:num`;`k:num`;`walked:kexpr`;`tele:kexpr list`;`leafR:kexpr`;`field:kexpr`;`tail:kexpr`;`n:kname`;`us:klevel list`;
   `ys:kexpr list`;`result:kexpr`;`rho:num->V`;`target:num->V`;`candidate:num->V`;`value:V`;`xs:V list`]
   SOURCE_POS_GENERATED_CANDIDATE_LEAF) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `count:num=k` SUBST_ALL_TAC THENL [ASM_MESON_TAC[EQ_ADD_LCANCEL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i h. source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd i=SOME h ==> source_bvarBound h=0`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_IMAGES_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho(source_readCtorFields d k nf)xs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_K53_NORMALIZED_ARGUMENT_FIT THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d+k`;`leaf:kexpr`;
      `source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd`;`dt:num`;`target:num->V`;`walked:kexpr`;
      `tele:kexpr list`;`leafR:kexpr`;`field:kexpr`;`tail:kexpr`;`ys:kexpr list`;`result:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`raw:kexpr`;`nf:kexpr`;`k:num`;`leaf:kexpr`;
   `rho:num->V`;`candidate:num->V`;`value:V`;`xs:V list`]SOURCE_POS_OPENED_PATH_TYPED_APPLICATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]]);;
let source_positivity_generated_typed_leaf_theorems=[
 "SOURCE_POS_GENERATED_TYPED_LEAF",SOURCE_POS_GENERATED_TYPED_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GENERATED TYPED LEAF VERIFIED] %s\n%!" name)source_positivity_generated_typed_leaf_theorems;;
