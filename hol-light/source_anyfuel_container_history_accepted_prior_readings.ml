(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_field_names;;
open Source_anyfuel_container_history_nonrecursive_constructor_semantics;;
open Source_anyfuel_prefix;;
open Source_block_formers;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_field_names;;
open Source_container_history_accepted_prior_readings;;
open Source_container_history_nonrecursive_constructor_semantics;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_nonrecursive_former_install;;
open Source_resolution_fields;;
open Source_resolution_semantic_rows;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_PRIOR_FIELD_READINGS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first phi rho values.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   ALL2(ALL2(source_priorCtorFields S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)(source_hiAt ctx 0)))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_ROOT_ROWS_FIELDS_REFLECT THEN
  MAP_EVERY EXISTS_TAC[`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`hs:kexpr list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];
    ASM_MESON_TAC[SOURCE_BLOCK_INDS_TABLES];
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;
      `sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_SEMANTICS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`st:source_nest_state`;`first:constant_val`] THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_accepted_prior_readings_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_PRIOR_FIELD_READINGS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_PRIOR_FIELD_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_prior_readings_theorems;;
