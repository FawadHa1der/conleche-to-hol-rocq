(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_accepted_root_records;;
open Source_anyfuel_container_history_accepted_operator_bounds;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_carrier_members;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_nest_records;;
open Source_recorded_carrier_members;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_CARRIER_MEMBERS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first phi rho values m idx z.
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
   st_mem S idx(source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)m) ==>
   (st_mem S z(st_app S(source_acceptedCarrier S cval(source_flattenEnv base)phi ctx rho values(iws phi)
      (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)m)idx) <=>
    ?j fs xs. source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs /\
     source_spineFit S cval(source_flattenEnv base)phi
       (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)fs xs /\
     source_indexValue S cval(source_flattenEnv base)phi(iws phi m)
       (source_consValues xs(source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs))
       (source_getDefault(source_recordedResults ctx p1 outs m)j[])=idx /\
     z=source_injection S(Level_eval phi(source_ctxSort ctx))j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`phi:kname->num`;
    `ctx:source_nest_ctx`;`rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p1:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`idx:V`;`z:V`]SOURCE_RECORDED_CARRIER_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MP_TAC(SPECL[`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `source_pureKnot mode anyFuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ANYFUEL_ACCEPTED_NONRECURSIVE_ROOT_RECORDS) THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];
    MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND) THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_accepted_carrier_members_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_CARRIER_MEMBERS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_CARRIER_MEMBERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_carrier_members_theorems;;
