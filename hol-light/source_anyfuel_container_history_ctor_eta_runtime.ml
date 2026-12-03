(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_container_history_accepted_single_eta;;
open Source_anyfuel_container_history_ctor_accepted_parameter_equal;;
open Source_anyfuel_container_history_ctor_accepted_parameter_fit;;
open Source_anyfuel_prefix;;
open Source_block_parameter_fit;;
open Source_block_telescope;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_single_eta;;
open Source_container_history_ctor_accepted_parameter_equal;;
open Source_container_history_ctor_accepted_parameter_fit;;
open Source_container_history_ctor_eta_runtime;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_instantiated_slots;;
open Source_former_slots;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NAMED_CTOR_ETA = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first m cv nf former closed phi us values params xs major.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))0=SOME(cv,nf) /\
   source_nthOption cvs m=SOME former /\ source_contextIndices ctx m=[] /\
   source_recordedFields ctx p1 allouts m=[source_readCtorFields(source_hiAt ctx 0)nf closed] /\
   LENGTH(source_formerParameters(source_ctxNumParams ctx)cv)=source_ctxNumParams ctx /\
   LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed)=nf /\ LENGTH values=source_ctxNumParams ctx /\ LENGTH params=source_ctxNumParams ctx /\ LENGTH xs=nf /\
   spine_slots S(source_namedRecordedCtor S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf 0 closed(Level_substFn phi(cv_lparams cv)us))(APPEND values xs) /\
   ~(spine_apps S(source_namedRecordedCtor S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf 0 closed(Level_substFn phi(cv_lparams cv)us))(APPEND values xs)=st_pt S) /\
   spine_slots S(source_namedFormer S cval(source_flattenEnv base)ctx former iws(source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m(Level_substFn phi(cv_lparams cv)us))params /\ st_IsTy S(spine_apps S(source_namedFormer S cval(source_flattenEnv base)ctx former iws(source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m(Level_substFn phi(cv_lparams cv)us))params) /\
   st_mem S major(spine_apps S(source_namedFormer S cval(source_flattenEnv base)ctx former iws(source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m(Level_substFn phi(cv_lparams cv)us))params) /\ ~(major=st_pt S) /\
   ALL2(source_weakEq S)values params /\
   ALL2(source_weakEq S)xs(MAP(\i. st_field S(SUC i)major)(source_indices nf)) ==>
   spine_apps S(source_namedRecordedCtor S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf 0 closed(Level_substFn phi(cv_lparams cv)us))(APPEND values xs)=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs`;`out:kenv`;
    `ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`0`;`closed:kexpr`;`phi:kname->num`;`us:klevel list`;`values:V list`;`xs:V list`]
    SOURCE_INSTANTIATED_CTOR_SLOTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_formerParameters(source_ctxNumParams ctx)former)=source_ctxNumParams ctx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_INDS_PARAMETERS_LENGTH;SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`ctx:source_nest_ctx`;`former:constant_val`;
    `iws:(kname->num)->num->num`;`source_recordedFields ctx p1 allouts`;`source_recordedResults ctx p1 allouts`;`m:num`;
    `Level_substFn phi(cv_lparams cv)us`;`params:V list`]SOURCE_NAMED_FORMER_SLOTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `values:V list=params` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUAL THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`m:num`;`0`;`cv:constant_val`;`nf:num`;
      `former:constant_val`;`Level_substFn phi(cv_lparams cv)us`;`\i:num. st_empty S`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_FIT THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
      `sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`m:num`;`0`;`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S major(st_app S(source_acceptedCarrier S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)ctx(\i. st_empty S)values(iws(Level_substFn phi(cv_lparams cv)us))
     (source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m)(source_tupW S(iws(Level_substFn phi(cv_lparams cv)us)m)[]))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMER_AT_NO_INDICES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_SINGLE_CARRIER_ETA THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`\i:num. st_empty S`;`values:V list`;`m:num`;
    `source_tupW S((iws:(kname->num)->num->num)(Level_substFn phi(cv_lparams cv)us)m)[]`;`source_readCtorFields(source_hiAt ctx 0)nf closed`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_EMPTY_INDEX_MEMBER];
    ACCEPT_TAC(REWRITE_RULE[ST_FIELD_PROJ](ASSUME
      `ALL2(source_weakEq S)xs(MAP(\i. st_field S(SUC i)major)(source_indices nf))`))]);;
let source_anyfuel_container_history_ctor_eta_runtime_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NAMED_CTOR_ETA",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NAMED_CTOR_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_ctor_eta_runtime_theorems;;
