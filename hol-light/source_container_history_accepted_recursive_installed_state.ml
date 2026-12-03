(* Persistent semantic state after an accepted constructor stage, including
   every checker service and every stored companion required by later blocks. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_lfp_state;;
open Source_recorded_lfp_signature;;
open Source_container_history_state;;
open Source_container_history_recursive_ctor_state;;
open Source_container_history_accepted_recursive_supported_state;;
open Source_container_history_accepted_recursive_coverages;;
let SOURCE_CONTAINER_HISTORY_LFP_INSTALLED_STATE = new_definition
 `source_containerHistoryLfpInstalledState S env cval blocks <=> source_containerHistoryState S cval env /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks`;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_INSTALLED_STATE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws blocks.
   SetTheory S /\ source_blockLevelParams p /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T ==>

   source_containerHistoryLfpInstalledState S(source_consBlockCtors(source_bs_nP p1)css out)(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out ctx iws p1 outs)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_LFP_INSTALLED_STATE] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`blocks:source_lfp_datum list`]SOURCE_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_STATE) THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_SUPPORTED_STATE) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_COVERAGES) THEN ASM_REWRITE_TAC[]]]);;
let source_container_history_accepted_recursive_installed_state_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_INSTALLED_STATE",SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_INSTALLED_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RECURSIVE INSTALLED STATE VERIFIED] %s\n%!" name)source_container_history_accepted_recursive_installed_state_theorems;;
