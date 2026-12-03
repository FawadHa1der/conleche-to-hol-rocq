(* Accepted singleton nonrecursive carriers supply the projected field
   fit and exact reconstruction used by eta fabrication. *)
open Con_leche;;
open Source_accepted_carrier_members;;
open Source_single_fibre_builder;;
let SOURCE_ACCEPTED_SINGLE_CARRIER_BUILDER = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values m idx fs major.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\ source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   m<LENGTH(source_ctxNames ctx) /\
   st_mem S idx(source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)m) /\
   source_recordedFields ctx p1 outs m=[fs] /\
   st_mem S major(st_app S(source_acceptedCarrier S cval(source_flattenEnv base)phi ctx rho values(iws phi)
     (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)m)idx) /\ ~(major=st_pt S) ==>
   source_spineFit S cval(source_flattenEnv base)phi
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)fs
     (MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs))) /\
   source_injection S(Level_eval phi(source_ctxSort ctx))0
     (MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs)))=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S major(source_blockFibre S cval(source_flattenEnv base)phi(Level_eval phi(source_ctxSort ctx))(iws phi m)
    (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)[fs](source_recordedResults ctx p1 outs m)idx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
      `st:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`phi:kname->num`;`rho:num->V`;`values:V list`;
      `m:num`;`idx:V`;`major:V`]SOURCE_ACCEPTED_NONRECURSIVE_CARRIER_MEMBERS) THEN
    ASM_SIMP_TAC[Source_ctor_sums.SOURCE_BLOCK_FIBRE_MEMBERS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_SINGLE_FIBRE_FIELD_BUILDER THEN
  MAP_EVERY EXISTS_TAC[`(iws:(kname->num)->num->num)phi m`;
    `source_recordedResults ctx p1 outs m`;`idx:V`] THEN ASM_REWRITE_TAC[]);;
let source_accepted_eta_builder_theorems=[
 "SOURCE_ACCEPTED_SINGLE_CARRIER_BUILDER",SOURCE_ACCEPTED_SINGLE_CARRIER_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED ETA BUILDER VERIFIED] %s\n%!" name)source_accepted_eta_builder_theorems;;
