(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_carrier_members;;
open Source_anyfuel_container_history_accepted_field_grading;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_carrier_members;;
open Source_container_history_accepted_field_grading;;
open Source_container_history_accepted_single_eta;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_sums;;
open Source_field_checked;;
open Source_single_fibre_eta;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_SINGLE_CARRIER_ETA = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first phi rho values m idx fs xs major.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   m<LENGTH(source_ctxNames ctx) /\
   st_mem S idx(source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)m) /\
   source_recordedFields ctx p1 outs m=[fs] /\
   source_spineFit S cval(source_flattenEnv base)phi
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)fs xs /\
   st_mem S major(st_app S(source_acceptedCarrier S cval(source_flattenEnv base)phi ctx rho values(iws phi)
      (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)m)idx) /\
   ~(major=st_pt S) /\
   ALL2(source_weakEq S)xs(MAP(\i. st_proj S(SUC i)major)(source_indices(LENGTH fs))) ==>
   source_injection S(Level_eval phi(source_ctxSort ctx))0 xs=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_goodFields S cval(source_flattenEnv base)phi
    (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)fs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
      `st:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`phi:kname->num`;`rho:num->V`;`values:V list`;
      `m:num`;`0`;`fs:kexpr list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELDS_GOOD) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S major(source_blockFibre S cval(source_flattenEnv base)phi(Level_eval phi(source_ctxSort ctx))(iws phi m)
    (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)[fs](source_recordedResults ctx p1 outs m)idx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
      `st:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`phi:kname->num`;`rho:num->V`;`values:V list`;
      `m:num`;`idx:V`;`major:V`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_CARRIER_MEMBERS) THEN
    ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_SINGLE_FIBRE_ETA THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`phi:kname->num`;`(iws:(kname->num)->num->num)phi m`;
    `source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs`;`fs:kexpr list`;
    `source_recordedResults ctx p1 outs m`;`idx:V`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_single_eta_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_SINGLE_CARRIER_ETA",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_SINGLE_CARRIER_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_single_eta_theorems;;
