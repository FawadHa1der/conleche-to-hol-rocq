(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* The executed recursive constructor checks determine the named value. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_lfp_state;;
open Source_accepted_root_records;;
open Source_crest_parameters;;
open Source_ctor_row_support;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_nonrecursive_ctor_member;;
open Source_recursive_named_ctor;;
open Source_container_history_recursive_ctor_data;;
let SOURCE_CONTAINER_HISTORY_RECURSIVE_NAMED_CONSTRUCTOR = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first
     cv cvTa nf j ks closed c m cs st os st' checked s prop large blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\ source_nestUniform ctx css=INR T /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   MEM cvTa cvs /\ cv_lparams cv=source_ctxLps ctx /\
   source_checkSumCtor(source_core mode)out out c(source_ctxLps ctx)(source_ctxNumParams ctx)
    (LENGTH(source_contextIndices ctx m))s prop large cv nf cvTa=INR checked /\
   source_findIndex c(source_ctxNames ctx)=SOME m /\
   source_nestCtors ctx(source_core mode)out(\crest. source_nestPos(source_core mode)out ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)os,st') /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) ==>
   !phi rho. st_mem S(source_namedRecordedCtor S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf j closed phi)
     (interp S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out(cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;
    `allouts:((source_nest_kind list#kexpr)list)list`;`rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`blocks:source_lfp_datum list`]
    SOURCE_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_DATA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)nf closed)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;
     `\c:constant_val#num. \q:source_nest_kind list#kexpr.
      ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))`;
     `m:num`;`j:num`;`cv:constant_val`;`nf:num`;`ks:source_nest_kind list`;`closed:kexpr`]SOURCE_RECORDED_PAIR_PROPERTY) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[SND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_RECURSIVE_NAMED_CONSTRUCTOR_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;`first:constant_val`;
    `cvTa:constant_val`;`ks:source_nest_kind list`;`c:kname`;`m:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;
    `os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`checked:constant_val#klevel list`;`s:klevel`;`prop:bool`;`large:bool`] THEN
  ASM_REWRITE_TAC[]);;
let source_container_history_recursive_ctor_member_theorems=["SOURCE_CONTAINER_HISTORY_RECURSIVE_NAMED_CONSTRUCTOR",SOURCE_CONTAINER_HISTORY_RECURSIVE_NAMED_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE CTOR ACCEPTED VERIFIED] %s\n%!" name)source_container_history_recursive_ctor_member_theorems;;
