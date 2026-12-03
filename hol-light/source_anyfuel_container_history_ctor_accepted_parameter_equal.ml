(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_container_history_ctor_accepted_parameter_fit;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_block_telescope;;
open Source_container_ctor_history_install;;
open Source_container_history_ctor_accepted_parameter_equal;;
open Source_container_history_ctor_accepted_parameter_fit;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_former_parameter_equality;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUAL = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first m j cv nf former phi rho values params.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_spineFit S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out phi rho
    (source_formerParameters(source_ctxNumParams ctx)cv)values /\
   source_nthOption cvs m=SOME former /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_ctxNumParams ctx)former)params /\
   ALL2(source_weakEq S)values params ==>
   values=params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_FIT THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
      `sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`phi:kname->num`;`source_pureKnot mode anyFuel`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`;
    `former:constant_val`;`rho:num->V`;`values:V list`;`params:V list`]SOURCE_ACCEPTED_PARAMETER_WEAK_EQUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ASM_MESON_TAC[]]);;
let source_anyfuel_container_history_ctor_accepted_parameter_equal_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUAL",SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_ctor_accepted_parameter_equal_theorems;;
