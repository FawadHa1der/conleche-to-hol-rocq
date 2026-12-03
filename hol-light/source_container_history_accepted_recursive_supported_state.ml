(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Actual recursive constructor installation preserves the full stored
   reading and name-support state with the newly constructed datum. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_lfp_state;;
open Source_container_state_transfer;;
open Source_checked_ctor_container_scope;;
open Source_accepted_candidate;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_block_shape;;
open Source_ctor_installer_fresh;;
open Source_ctor_model_fold;;
open Source_container_history_accepted_operator_bounds;;
open Source_recorded_lfp_signature;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_recursive_former_state;;
open Source_container_history_recursive_ctor_model;;
open Source_stored_former_state_transfer;;
open Source_container_history_accepted_domain_coverage;;
open Source_ctor_inductive_reflect;;
open Source_ctor_retained_names;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_SUPPORTED_STATE = prove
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
   source_lfpContainerSupportedState S(source_consBlockCtors(source_bs_nP p1)css out)(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out ctx iws p1 outs)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FORMER_STATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`blocks:source_lfp_datum list`]
    SOURCE_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_MODEL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_consBlockCtors(source_bs_nP p1)css out=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out` ASSUME_TAC THENL
   [SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;SOURCE_BLOCK_ALL_CTORS]];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out ctx iws p1 outs)(source_consBlockCtors(source_bs_nP p1)css out)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CONSTRUCTED_CTORS_RETAINED_NAMES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posExpansionScope(source_consBlockCtors(source_bs_nP p1)css out)
    (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])[]` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTORS_EXPANSION_SCOPE THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;
      `cvs:constant_val list`;`source_core mode`;`sorts:((klevel list)list)list`;
      `source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs`] THEN
    SUBGOAL_THEN `source_lfpNames(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
      source_memberNames p1` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES] THEN
      MP_TAC(SPECL[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;
        `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`]
       SOURCE_ACCEPTED_CONTEXT_LAYOUT) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[MEM_APPEND;MEM] THEN
    MATCH_ACCEPT_TAC(CONJUNCT2(REWRITE_RULE[SOURCE_LFP_CONTAINER_FORMER_STATE]
      (ASSUME `source_lfpContainerFormerState S out
        (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)
        (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`)));ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CONTAINER_FORMER_STATE_TRANSFER THEN MAP_EVERY EXISTS_TAC[`out:kenv`;`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_DOMAIN_COVERAGE) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE];
    MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_EXTEND THEN MAP_EVERY EXISTS_TAC[`out:kenv`;`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs`] THEN ASM_REWRITE_TAC[]]);;
let source_container_history_accepted_recursive_supported_state_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_SUPPORTED_STATE",SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_SUPPORTED_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RECURSIVE SUPPORTED STATE VERIFIED] %s\n%!" name)source_container_history_accepted_recursive_supported_state_theorems;;
