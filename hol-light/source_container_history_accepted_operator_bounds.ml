(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Checked mutual rows provide bounds for every actual operator field. *)
open Con_leche;;
open Source_container_history_services;;
open Source_accepted_root_records;;
open Source_block_shape;;
open Source_constructor_indices;;
open Source_former_results;;
open Source_container_history_accepted_field_bounds;;
open Source_recorded_operator_bounds;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_recorded_carrier_closed;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT = prove
 (`!r env p isRec out cvs p1 cr css sorts. source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) ==>
   css=MAP source_ms_ctors(source_bs_members p1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_bs_members p1)=LENGTH(cvs:constant_val list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`]
     SOURCE_BLOCK_INDS_NAMES) THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES] THEN MESON_TAC[LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`cr:source_calls`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;`cvs:constant_val list`;
    `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_CHECKED_CTOR_ROWS) THEN ASM_REWRITE_TAC[FST]);;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   !m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval(source_flattenEnv base)phi
      (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)(Level_eval phi(source_ctxSort ctx))fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL2(ALL2(\c q. source_fieldBounds S cval(source_flattenEnv base)phi
    (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)
    (Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))
     (css:((constant_val#num)list)list)(outs:((source_nest_kind list#kexpr)list)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `source_fieldBounds S cval(source_flattenEnv base)phi(source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)(Level_eval phi(source_ctxSort ctx))`;
    `m:num`;`j:num`;`fs:kexpr list`]SOURCE_RECORDED_FIELD_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ASM_MESON_TAC[]]]);;
let source_container_history_accepted_operator_bounds_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT",SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT;
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND",SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED OPERATOR BOUNDS VERIFIED] %s\n%!" name)source_container_history_accepted_operator_bounds_theorems;;
