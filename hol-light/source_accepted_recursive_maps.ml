(* Accepted sort checks bound every actual candidate field in the frozen
   model. This establishes tuple mapping for arbitrary recursive blocks,
   without assuming accessibility, monotonicity or a replacement operator. *)
open Con_leche;;
open Source_recursive_prior_bounds;;
open Source_accepted_operator_bounds;;
open Source_recorded_lfp_signature;;
let SOURCE_ACCEPTED_RECURSIVE_OPERATOR_MAPS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   c_mapsTuple(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))
    (source_ctorOperator S cval(source_flattenEnv base)phi(Level_eval phi(source_ctxSort ctx))(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))
     (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi))
     (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1) /\ source_ctxNames ctx=source_memberNames p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT;Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_OPERATOR_MAPS THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`X:num->V`;`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL2(ALL2(\c q. source_fieldBounds S cval(source_flattenEnv base)phi
    (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)
    (Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))
     (css:((constant_val#num)list)list)(outs:((source_nest_kind list#kexpr)list)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL SOURCE_RECURSIVE_PRIOR_CANDIDATE_BOUNDS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
   `source_fieldBounds S cval(source_flattenEnv base)phi
    (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)(Level_eval phi(source_ctxSort ctx))`;
   `m:num`;`j:num`;`fs:kexpr list`]SOURCE_RECORDED_FIELD_AT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_ACCEPTED_RECORDED_LFP_MAPS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T ==>
   !phi params. source_lfpParamSat S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)phi params ==>
   c_mapsTuple(st_core S)(source_lfpLevel(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)phi)
    (source_lfpWidth(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs))
    (source_lfpIndexSpace S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)phi params)
    (source_lfpOperator(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)phi params)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_PARAM_SAT] THEN
  ONCE_REWRITE_TAC[ASSUME `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `values:V list`(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_OPERATOR_AT;SOURCE_RECORDED_LFP_INDEX] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_WIDTH] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_RECURSIVE_OPERATOR_MAPS THEN
  MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
   `mode:source_mode`;`st:source_nest_state`;`first:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_accepted_recursive_maps_theorems=[
 "SOURCE_ACCEPTED_RECURSIVE_OPERATOR_MAPS",SOURCE_ACCEPTED_RECURSIVE_OPERATOR_MAPS;
 "SOURCE_ACCEPTED_RECORDED_LFP_MAPS",SOURCE_ACCEPTED_RECORDED_LFP_MAPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RECURSIVE MAPS VERIFIED] %s\n%!" name)source_accepted_recursive_maps_theorems;;
