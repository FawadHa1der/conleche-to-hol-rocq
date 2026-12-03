(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_ctor_domains;;
open Source_anyfuel_container_history_accepted_recursive_support;;
open Source_anyfuel_container_history_resolution_fold_services;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_full_table_names;;
open Source_anyfuel_prefix;;
open Source_anyfuel_uniform_crest_support;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_ctor_domains;;
open Source_container_history_accepted_frozen_domains;;
open Source_container_history_accepted_recursive_support;;
open Source_container_history_resolution_fold_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_domain_prior_rows;;
open Source_full_table_names;;
open Source_nest_root;;
open Source_nonrecursive_former_install;;
open Source_recorded_former_context;;
open Source_resolution_ctor_checks;;
open Source_resolution_fields;;
open Source_uniform_crest_support;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FROZEN_CTOR_DOMAINS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. ALL2(ALL2(source_ctorDomainReading S cval(source_flattenEnv base)phi(source_hiAt ctx 0)
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `phi:kname->num` THEN
  MATCH_MP_TAC SOURCE_ROOT_DOMAIN_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`source_recordedFormerReadings S cval(source_flattenEnv base)ctx(\phi m. 0)p1 outs cvs`;`out:kenv`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
    ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_pureKnot mode anyFuel`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
     `ctx:source_nest_ctx`;`hs:kexpr list`;`\(phi:kname->num)(m:num). 0`;
     `outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_FORMERS_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE;SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];MESON_TAC[]];
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_RECORD_SUPPORT THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
     `hs:kexpr list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`c:constant_val#num`;`crest:kexpr`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CREST_PRIOR_SUPPORT THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
     `hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;
     `cs:(constant_val#num)list`;`c:constant_val#num`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
     `st:source_nest_state`;`\(phi:kname->num)(m:num). 0`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_DOMAIN_READINGS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CREST_PRIOR_SUPPORT = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel cs c crest.
   source_containerHistoryState S cval(source_flattenEnv base) /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\ MEM cs css /\ MEM c cs /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
    (source_instantiateLevels(cv_lparams(FST c))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest ==>
   source_constsResolve(source_flattenEnv base)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv base)(source_flattenEnv base)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionNames(source_flattenEnv base)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode anyFuel)out(FST(c:constant_val#num))=INR T /\
   source_nestUniformOk ctx(FST c)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;
     `p1:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
    ASM_REWRITE_TAC[FST] THEN UNDISCH_TAC `source_nestUniform ctx css=INR T` THEN
    REWRITE_TAC[SOURCE_NEST_UNIFORM_RUN;GSYM ALL_MEM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_CHECKED_UNIFORM_CREST_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
   `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`FST(c:constant_val#num)`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_frozen_domains_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FROZEN_CTOR_DOMAINS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FROZEN_CTOR_DOMAINS;
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CREST_PRIOR_SUPPORT",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CREST_PRIOR_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_frozen_domains_theorems;;
