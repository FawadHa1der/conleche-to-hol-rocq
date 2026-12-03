(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_container_history_accepted_field_bounds;;
open Source_anyfuel_prefix;;
open Source_block_shape;;
open Source_constructor_indices;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_field_bounds;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_former_results;;
open Source_recorded_carrier_closed;;
open Source_recorded_operator_bounds;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first phi rho values.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\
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
   [MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `source_fieldBounds S cval(source_flattenEnv base)phi(source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)(Level_eval phi(source_ctxSort ctx))`;
    `m:num`;`j:num`;`fs:kexpr list`]SOURCE_RECORDED_FIELD_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ASM_MESON_TAC[]]]);;
let source_anyfuel_container_history_accepted_operator_bounds_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_operator_bounds_theorems;;
