(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_container_history_nonrecursive_ctor_data;;
open Source_anyfuel_contextual_single_builder;;
open Source_anyfuel_prefix;;
open Source_constants;;
open Source_container_ctor_history_install;;
open Source_container_history_nonrecursive_ctor_data;;
open Source_container_history_nonrecursive_single_builder;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_contextual_single_builder;;
open Source_crest_parameters;;
open Source_ctor_parameter_fit;;
open Source_ctor_return_guards;;
open Source_ctor_row_support;;
open Source_declaration_checks;;
open Source_nest_records;;
open Source_nonrecursive_former_install;;
open Source_recorded_former_context;;
open Source_resolution_fields;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_SINGLE_CTOR_BUILDER = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first
     cv cvTa nf j ks closed c m cs st os st' checked s prop large phi values iw idx major.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   MEM cvTa cvs /\ cv_lparams cv=source_ctxLps ctx /\
   source_checkSumCtor(source_pureKnot mode anyFuel)out out c(source_ctxLps ctx)(source_ctxNumParams ctx)
    (LENGTH(source_contextIndices ctx m))s prop large cv nf cvTa=INR checked /\
   source_findIndex c(source_ctxNames ctx)=SOME m /\
   source_nestCtors ctx(source_pureKnot mode anyFuel)out(\crest. source_nestPos(source_pureKnot mode anyFuel)out ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)os,st') /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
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
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;
    `allouts:((source_nest_kind list#kexpr)list)list`;`rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`]
    SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_DATA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)nf closed)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;
     `\c:constant_val#num. \q:source_nest_kind list#kexpr.
      ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))`;
     `m:num`;`j:num`;`cv:constant_val`;`nf:num`;`ks:source_nest_kind list`;`closed:kexpr`]SOURCE_RECORDED_PAIR_PROPERTY) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[SND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`c:kname`;`source_ctxLps ctx`;`source_ctxNumParams ctx`;
      `LENGTH(source_contextIndices ctx m)`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;
      `cvTa:constant_val`;`checked:constant_val#klevel list`]SOURCE_SUM_CTOR_PARAMETER_CHECKS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctorReturnChecked out c(source_ctxLps ctx)(source_ctxNumParams ctx)
    (LENGTH(source_contextIndices ctx m))cv nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUM_CTOR_RETURN_CHECKED];ALL_TAC] THEN
  SUBGOAL_THEN `GSat S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out
    (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx(\i. st_empty S)values iws p1 allouts)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_CARRIER_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`first:constant_val`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames cval(source_flattenEnv base)
    (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];ALL_TAC] THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`;`ctx:source_nest_ctx`;`hs:kexpr list`]
    Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`phi:kname->num`;`values:V list`](ASSUME
   `!phi values. source_spineFit S cval(source_flattenEnv base)phi(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values ==>
     !m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 allouts m)j=SOME fs /\
      ~(Level_eval phi(source_ctxSort ctx)=0) ==>
      source_fieldBounds S cval(source_flattenEnv base)phi
       (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx(\i. st_empty S)values iws p1 allouts)
       (Level_eval phi(source_ctxSort ctx))fs`)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MATCH_MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;
    `source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs`;`out:kenv`;`phi:kname->num`;
    `ctx:source_nest_ctx`;`\i:num. st_empty S`;`values:V list`;`iws:(kname->num)->num->num`;`p1:source_block_shape`;
    `allouts:((source_nest_kind list#kexpr)list)list`;`source_pureKnot mode anyFuel`;`source_whnfWalkFuel`;`hs:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`c:kname`;`m:num`;`j:num`;`source_pureKnot mode anyFuel`;
    `p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`mode:source_mode`;`anyFuel:num`;`iw:num`;`idx:V`;`major:V`]
    SOURCE_ANYFUEL_CONTEXTUAL_SINGLE_CTOR_BUILDER) THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_nonrecursive_single_builder_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_SINGLE_CTOR_BUILDER",SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_SINGLE_CTOR_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_nonrecursive_single_builder_theorems;;
