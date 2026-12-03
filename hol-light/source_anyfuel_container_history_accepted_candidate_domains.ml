(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_accepted_lfp;;
open Source_anyfuel_container_history_accepted_recorded_domains;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_candidate_domains;;
open Source_container_history_accepted_recorded_domains;;
open Source_container_history_services;;
open Source_container_history_state;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CANDIDATE_DOMAIN_FIELDS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st m j fs.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   ?c q crest. source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME c /\
    source_nthOption(source_getDefault outs m[])j=SOME q /\
    fs=source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q) /\
    source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
      (source_instantiateLevels(cv_lparams(FST c))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest /\
    (?fvs result. source_openPisAtFvars(SND c)crest(source_hiAt ctx 0)=SOME(fvs,result)) /\
    (!first phi rho values iws X fvs result.
      source_nthOption cvs 0=SOME first /\
      source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
      c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
       (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values iws)X /\
      source_openPisAtFvars(SND c)crest(source_hiAt ctx 0)=SOME(fvs,result) ==>
      source_fieldsEqual S cval(source_flattenEnv base)phi
       (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values iws X)
       fs(source_readFields(source_hiAt ctx 0)(MAP source_fvarTypeD fvs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`m:num`;`j:num`;`fs:kexpr list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_DOMAIN_FIELDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr`
   (X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`;`crest:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`first:constant_val`;`phi:kname->num`;`rho:num->V`;`values:V list`;`iws:num->num`;
   `X:num->V`;`vs:kexpr list`;`tail:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S cval(source_flattenEnv base)(source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values iws X)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_ACCEPTED_FRAME] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`phi:kname->num`;`source_pureKnot mode anyFuel`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`;
      `ctx:source_nest_ctx`;`hs:kexpr list`;`rho:num->V`;`values:V list`;`iws:num->num`;`X:num->V`]SOURCE_ACCEPTED_CANDIDATE_CONTEXT) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_ACCEPTED_INDEX_SPACE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];
    ASM_MESON_TAC[]]);;
let source_anyfuel_container_history_accepted_candidate_domains_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CANDIDATE_DOMAIN_FIELDS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CANDIDATE_DOMAIN_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_candidate_domains_theorems;;
