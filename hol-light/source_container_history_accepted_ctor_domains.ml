(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Accepted recursive or nonrecursive blocks construct ordered domain
   readings in their actual former model, at every universe valuation. *)
open Con_leche;;
open Source_container_history_services;;
open Source_block_decl_scope;;
open Source_constants;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_ctor_domain_rows;;
open Source_container_history_recursive_formers;;
open Source_accepted_root_records;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_DOMAIN_READINGS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. ALL2(ALL2(source_ctorDomainReading S
    (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_hiAt ctx 0)
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `phi:kname->num` THEN
  SUBGOAL_THEN `source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)
   out phi(source_core mode)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
     `st:source_nest_state`;`iws:(kname->num)->num->num`]SOURCE_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ROOT_DOMAIN_READINGS THEN
  MAP_EVERY EXISTS_TAC[`source_core mode`;`source_emptyNestState`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_core mode`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
     `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN
    ASM_REWRITE_TAC[FST;GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[]]);;
let source_container_history_accepted_ctor_domains_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_DOMAIN_READINGS",SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_DOMAIN_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED CTOR DOMAINS VERIFIED] %s\n%!" name)source_container_history_accepted_ctor_domains_theorems;;
