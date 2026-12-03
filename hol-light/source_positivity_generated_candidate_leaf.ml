(* The actual generated recursive field applies its fitted arguments to
   the same positivity leaf in any admissible carrier candidate frame. *)
open Con_leche;;
open Source_positivity_k53_opened_leaf;;
open Source_positivity_generated_active_leaf;;
open Source_k53_normalized_arguments;;
open Source_positivity_path_arguments;;
open Source_field_open_images;;
let SOURCE_POS_GENERATED_CANDIDATE_LEAF = prove
 (`!S cval env phi ctx prog hi fd d nf leafDepth leaf roots dt k walked tele leafR field tail n us ys result
    rho target candidate value xs.
   let f=source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd in
   SetTheory S /\ source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_hiAt ctx(LENGTH prog)<=hi /\ hi<=d /\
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
   leafDepth=d+k /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   (?name levels actual.
    getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst name levels /\
    source_instPisWith ys field=SOME actual /\
    source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages f d dt)leaf)) /\
   st_mem S(spine_apps S value xs)
    (interp S cval env(source_readAt leafDepth leaf)phi(source_consValues xs candidate))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=k` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d` ASSUME_TAC THENL [ASM_MESON_TAC[LE_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `!i h. source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd i=SOME h ==> source_bvarBound h=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_IMAGES_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))leaf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GENERATED_ACTIVE_LEAF THEN
    MAP_EVERY EXISTS_TAC[`hi:num`;`fd:num`;`d:num`;`nf:kexpr`;`leafDepth:num`;`field:kexpr`;`tele:kexpr list`;`tail:kexpr`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
    `roots:source_pos_tree list`;`source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd`;`dt:num`;`field:kexpr`;
    `tele:kexpr list`;`tail:kexpr`;`n:kname`;`us:klevel list`;`walked:kexpr`;`ys:kexpr list`;`result:kexpr`]
    SOURCE_POS_K53_OPENED_LEAF) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC SOURCE_FIELD_OPEN_HOLE_AGREEMENT THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `levels:klevel list`(X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `leafDepth=d+k` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC[`name:kname`;`levels:klevel list`;`actual:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_PATH_CANDIDATE_APPLICATION THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`k:num`;`rho:num->V`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_K53_NORMALIZED_ARGUMENT_FIT THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`leafDepth:num`;`leaf:kexpr`;
    `source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd`;`dt:num`;`target:num->V`;`walked:kexpr`;
    `tele:kexpr list`;`leafR:kexpr`;`field:kexpr`;`tail:kexpr`;`ys:kexpr list`;`result:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_positivity_generated_candidate_leaf_theorems=[
 "SOURCE_POS_GENERATED_CANDIDATE_LEAF",SOURCE_POS_GENERATED_CANDIDATE_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GENERATED CANDIDATE LEAF VERIFIED] %s\n%!" name)source_positivity_generated_candidate_leaf_theorems;;
