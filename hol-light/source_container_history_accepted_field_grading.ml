(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Exact accepted records yield a graded prior telescope at every stored
   constructor position, without a name-resolution or grading service. *)
open Con_leche;;
open Source_container_history_services;;
open Source_accepted_root_records;;
open Source_container_history_accepted_prior_readings;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_prior_field_grading;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELDS_GOOD = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values m j fs.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   source_goodFields S cval(source_flattenEnv base)phi
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECORDED_PRIOR_GOOD THEN
  MAP_EVERY EXISTS_TAC[`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs`;`out:kenv`;
    `ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`phi:kname->num`;`rho:num->V`;`values:V list`]
      SOURCE_CONTAINER_HISTORY_ACCEPTED_PRIOR_FIELD_READINGS) THEN ASM_REWRITE_TAC[]);;
let source_container_history_accepted_field_grading_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELDS_GOOD",SOURCE_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELDS_GOOD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED FIELD GRADING VERIFIED] %s\n%!" name)source_container_history_accepted_field_grading_theorems;;
