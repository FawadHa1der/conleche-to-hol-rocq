(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_accepted_root_records;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_prefix;;
open Source_block_decl_scope;;
open Source_constants;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_ctor_domains;;
open Source_container_history_recursive_formers;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_domain_rows;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_DOMAIN_READINGS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. ALL2(ALL2(source_ctorDomainReading S
    (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_hiAt ctx 0)
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `phi:kname->num` THEN
  SUBGOAL_THEN `source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)
   out phi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
     `st:source_nest_state`;`iws:(kname->num)->num->num`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ROOT_DOMAIN_READINGS THEN
  MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_emptyNestState`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_FORMER_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
     `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN
    ASM_REWRITE_TAC[FST;GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[]]);;
let source_anyfuel_container_history_accepted_ctor_domains_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_DOMAIN_READINGS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_DOMAIN_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_ctor_domains_theorems;;
