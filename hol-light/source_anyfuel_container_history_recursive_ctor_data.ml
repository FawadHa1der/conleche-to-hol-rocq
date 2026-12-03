(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_accepted_root_records;;
open Source_anyfuel_container_history_accepted_recursive_lfp_core;;
open Source_anyfuel_container_history_accepted_recursive_support;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_container_history_resolution_fold_services;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_accepted_recursive_lfp_core;;
open Source_container_history_accepted_recursive_support;;
open Source_container_history_nonrecursive_ctor_data;;
open Source_container_history_recursive_ctor_data;;
open Source_container_history_recursive_formers;;
open Source_container_history_resolution_fold_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_recursive_reading_support;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_DATA = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\ source_nestUniform ctx css=INR T /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\ source_nthOption cvs 0=SOME first ==>
   GradedEnvModel S(source_flattenEnv base)cval /\ source_storedResolved(source_flattenEnv base)(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi(source_pureKnot mode anyFuel)) /\
   (!phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel)) /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\
   source_lfpCore S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs) /\
   ALL2(ALL2(\c q. ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))
    (MAP source_ms_ctors(source_bs_members p1))outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE THEN MAP_EVERY EXISTS_TAC
     [`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`source_pureKnot mode anyFuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
      `mode:source_mode`;`anyFuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];
    ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];
    ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];
    ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];
    MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_FORMER_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`base:source_full_env`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_LFP_CORE) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_RECORD_FIELDS_SUPPORT THEN
    MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_RECORD_SUPPORT) THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_recursive_ctor_data_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_DATA",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTOR_DATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_ctor_data_theorems;;
