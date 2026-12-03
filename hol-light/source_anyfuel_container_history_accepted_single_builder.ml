(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_container_history_nonrecursive_single_builder;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_accepted_single_builder;;
open Source_container_history_nonrecursive_single_builder;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_accepted_calls;;
open Source_root_ctor_origins;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_ACCEPTED_SINGLE_BUILDER = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first cv nf j ks closed m phi values iw idx major.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) /\
   source_spineFit S cval(source_flattenEnv base)phi(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values /\
   source_recordedFields ctx p1 allouts m=[source_readCtorFields(source_hiAt ctx 0)nf closed] /\
   st_mem S major(source_blockFibre S cval(source_flattenEnv base)phi(Level_eval phi(source_ctxSort ctx))iw
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx(\i. st_empty S)values iws p1 allouts)
     [source_readCtorFields(source_hiAt ctx 0)nf closed](source_recordedResults ctx p1 allouts m)idx) /\
   ~(major=st_pt S) ==>
   spine_slots S(source_recordedCtorAt S cval(source_flattenEnv base)phi ctx(\i. st_empty S)values iws p1 allouts j nf closed)
    (MAP(\i. st_field S(SUC i)major)(source_indices nf)) /\
   spine_apps S(source_recordedCtorAt S cval(source_flattenEnv base)phi ctx(\i. st_empty S)values iws p1 allouts j nf closed)
    (MAP(\i. st_field S(SUC i)major)(source_indices nf))=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_ACCEPTED_CTOR_CALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_recordedCtorCall(source_pureKnot mode anyFuel)out ctx hs(cv,nf)(ks,closed)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_ROOT_INDEXED_CTOR_CALL THEN
    MAP_EVERY EXISTS_TAC[`css:((constant_val#num)list)list`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `source_emptyNestState`;`rootst:source_nest_state`;`p1:source_block_shape`;`m:num`;`j:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECORDED_CTOR_CALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `os:(source_nest_kind list#kexpr)list`(X_CHOOSE_THEN `st':source_nest_state` ASSUME_TAC)))) THEN
  MATCH_MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
    `base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
    `ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
    `mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;`rootst:source_nest_state`;
    `iws:(kname->num)->num->num`;`first:constant_val`;`cv:constant_val`;`cvTa:constant_val`;`nf:num`;`j:num`;
    `ks:source_nest_kind list`;`closed:kexpr`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;`m:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;
    `checked:constant_val#klevel list`;`source_bs_resSort p1`;`source_bs_isProp p1`;`source_bs_large p1`;
    `phi:kname->num`;`values:V list`;`iw:num`;`idx:V`;`major:V`]SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_SINGLE_CTOR_BUILDER) THEN
  ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_single_builder_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_ACCEPTED_SINGLE_BUILDER",SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_ACCEPTED_SINGLE_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_single_builder_theorems;;
