(* An actual fitting normalized constructor telescope supplies the raw
   field context and the exact leaf reached by the generated recursive call. *)
open Con_leche;;
open Source_positivity_selected_typed_path;;
open Source_positivity_generated_typed_leaf;;
open Source_normalized_field_member;;
open Source_positivity_opened_path;;
let SOURCE_POS_SELECTED_GENERATED_LEAF = prove
 (`!S cval env phi r ctx prog base n cur ks nds body roots rho values i nf value candidate
   hi fd d dt k walked tele leafR field tail name us ys result reference target args.
   let f=source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd in
   source_posDeriv r env ctx(SourcePosTele prog base n 0 cur ks nds body)roots /\
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   source_framedTypeAt S cval env phi rho base cur /\
   source_spineFit S cval env phi rho(source_readFields base nds)values /\
   source_nthOption nds i=SOME nf /\ source_nthOption values i=SOME value /\
   candidate=source_consValues(source_take i values)rho /\ d=base+i /\
   source_hiAt ctx(LENGTH prog)<=hi /\ hi<=d /\
   (!j h. source_nestHoleImg ctx prog j=SOME h ==> source_bvarBound h=0) /\
   source_partialImages S cval env phi f d dt reference target /\ source_restoreRange d dt f /\
   source_stripPis k walked=SOME(tele,leafR) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\
   getAppFn tail=EConst name us /\ source_nestOcc(source_ctxNames ctx)0 0 tail /\
   source_openPisAtFvars k walked dt=SOME(ys,result) /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))reference candidate /\
   source_spineFit S cval env phi target(source_readFields dt(MAP source_fvarTypeD ys))args ==>
   ?raw leaf.
    source_posOpenedPath r env ctx prog d raw nf k leaf /\ source_posScopedPath ctx prog d nf(d+k)leaf /\
    source_posFieldLeaf ctx prog leaf roots /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
    source_framedTypeAt S cval env phi(source_consValues args candidate)(d+k)leaf /\
    st_mem S(spine_apps S value args)(interp S cval env(source_readAt(d+k)leaf)phi(source_consValues args candidate))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:num`;`n:num`;`0`;`cur:kexpr`;`ks:source_nest_kind list`;
   `nds:kexpr list`;`body:kexpr`;`roots:source_pos_tree list`;`rho:num->V`;`values:V list`;`i:num`;`nf:kexpr`]
   SOURCE_POS_SELECTED_TYPED_PATH) THEN REWRITE_TAC[ADD_CLAUSES] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `count:num`(X_CHOOSE_THEN `leaf:kexpr`
    (STRIP_ASSUME_TAC o REWRITE_RULE[GSYM(ASSUME `d=base+i`);
     GSYM(ASSUME `candidate=source_consValues(source_take i values)rho`)]))))] THEN
  SUBGOAL_THEN `st_mem S value(interp S cval env(source_readAt d nf)phi candidate)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`i:num`;`nds:kexpr list`;`values:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num`;`nf:kexpr`;`value:V`]SOURCE_READ_FIELDS_FITTED_NTH) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `d=base+i`);GSYM(ASSUME `candidate=source_consValues(source_take i values)rho`)]];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`fd:num`;`d:num`;`raw:kexpr`;`nf:kexpr`;
   `count:num`;`leaf:kexpr`;`roots:source_pos_tree list`;`dt:num`;`k:num`;`walked:kexpr`;`tele:kexpr list`;`leafR:kexpr`;
   `field:kexpr`;`tail:kexpr`;`name:kname`;`us:klevel list`;`ys:kexpr list`;`result:kexpr`;
   `reference:num->V`;`target:num->V`;`candidate:num->V`;`value:V`;`args:V list`]
   SOURCE_POS_GENERATED_TYPED_LEAF) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  UNDISCH_TAC `count:num=k` THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC[`raw:kexpr`;`leaf:kexpr`] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC(ISPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `d:num`;`raw:kexpr`;`nf:kexpr`;`k:num`;`leaf:kexpr`]SOURCE_POS_OPENED_PATH_SCOPED) THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_selected_generated_leaf_theorems=["SOURCE_POS_SELECTED_GENERATED_LEAF",SOURCE_POS_SELECTED_GENERATED_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED GENERATED LEAF VERIFIED] %s\n%!" name)source_positivity_selected_generated_leaf_theorems;;
