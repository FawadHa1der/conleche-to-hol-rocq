(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_recursive_ctor_ready;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_block_shape;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_ctor_installed_model;;
open Source_container_history_recursive_ctor_model;;
open Source_container_history_recursive_ctor_ready;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_ctor_installed_model;;
open Source_ctor_installer_fresh;;
open Source_ctor_model_fold;;
open Source_recorded_former_context;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_MODEL = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\ source_nestUniform ctx css=INR T /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first ==>
   GradedEnvModel S(source_consBlockCtors(source_bs_nP p1)css out)
    (source_recordedCtorReadings S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts) /\
   GradedTransfer S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out
    (source_recordedCtorReadings S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)
    (source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_consBlockCtors(source_bs_nP p1)css out=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out`
   SUBST1_TAC THENL [ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;SOURCE_BLOCK_ALL_CTORS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECORDED_CTOR_READINGS] THEN MATCH_MP_TAC SOURCE_CTORS_FOLD_MODEL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_pureKnot mode anyFuel`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `iws:(kname->num)->num->num`;`allouts:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_FORMERS_TRANSFER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE;SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];MESON_TAC[]];
    MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `source_pureKnot mode anyFuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_READY THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`rootst:source_nest_state`;`first:constant_val`;`blocks:source_lfp_datum list`] THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_recursive_ctor_model_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_MODEL",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_ctor_model_theorems;;
