(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_ctor_eta_spine;;
open Source_anyfuel_prefix;;
open Source_block_formers;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_container_ctor_history_install;;
open Source_container_history_ctor_eta_family;;
open Source_container_history_ctor_eta_spine;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_eta_origins;;
open Source_ctor_installer_fresh;;
open Source_eta_family;;
open Source_former_results;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_FAMILY = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first m former reading installed.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   reading=source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts /\ installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out /\
   source_nthOption cvs m=SOME former ==>
   source_etaFamily S reading installed(cv_name former)former(source_blockCapsAt p1 m isRec)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_FAMILY] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_bs_members p1)` ASSUME_TAC THENL
   [(fun goal ->
     let run=ASSUME `source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1)` in
     let names=MATCH_MP(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
       `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`]SOURCE_BLOCK_INDS_NAMES)run in
     let length th=REWRITE_RULE[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP](AP_TERM `LENGTH:kname list->num` th) in
     let lens=TRANS(length(CONJUNCT1 names))(SYM(length(CONJUNCT2 names))) in
     let bound=CONJUNCT1(REWRITE_RULE[SOURCE_NTH_OPTION_RUN](ASSUME `source_nthOption cvs m=SOME(former:constant_val)`)) in
     MATCH_ACCEPT_TAC(REWRITE_RULE[lens]bound)goal);ALL_TAC] THEN
  SUBGOAL_THEN `source_allCtors p1=source_allCtors p` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_BLOCK_INDS_RUN](ASSUME
      `source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1)`)) THEN
    MESON_TAC[SOURCE_BLOCK_SORT_CTORS];ALL_TAC] THEN
  SUBGOAL_THEN `np=caps_etaParams(source_blockCapsAt p1 m isRec) /\ nf=caps_etaFields(source_blockCapsAt p1 m isRec)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`p1:source_block_shape`;`m:num`;`isRec:bool`;`out:kenv`;`ctor:constant_val`;`np:num`;`nf:num`]
      SOURCE_BLOCK_ETA_CTOR_COUNTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`us:klevel list`;`vs:klevel list`;`xs:V list`;`ps:V list`;`major:V`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`m:num`;`former:constant_val`;
    `reading:kname->(kname->num)->V`;`installed:kenv`;`phi:kname->num`;`us:klevel list`;`vs:klevel list`;`xs:V list`;`ps:V list`;`major:V`]
    SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_SPINE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_anyfuel_container_history_ctor_eta_family_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_FAMILY",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_FAMILY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_ctor_eta_family_theorems;;
