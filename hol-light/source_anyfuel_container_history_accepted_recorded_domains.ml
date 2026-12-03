(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_container_history_accepted_frozen_domains;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_frozen_domains;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_accepted_recorded_domains;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_recorded_domain_selection;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_DOMAIN_FIELDS = prove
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
    (!phi rho fvs result. GSat S cval (source_flattenEnv base)(source_variableContext(APPEND(source_ctxParams ctx)hs))phi rho /\
      source_openPisAtFvars(SND c)crest(source_hiAt ctx 0)=SOME(fvs,result) ==>
      source_fieldsEqual S cval (source_flattenEnv base) phi rho fs(source_readFields(source_hiAt ctx 0)(MAP source_fvarTypeD fvs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`;`fs:kexpr list`]
    SOURCE_RECORDED_DOMAIN_FIELDS) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FROZEN_CTOR_DOMAINS) THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_recorded_domains_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_DOMAIN_FIELDS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_DOMAIN_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_recorded_domains_theorems;;
