(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_ctor_parameter_coverage;;
open Source_anyfuel_container_history_accepted_ctor_return_arity_coverage;;
open Source_anyfuel_container_history_accepted_ctor_value_coverage;;
open Source_anyfuel_container_history_accepted_recursive_installed_state;;
open Source_anyfuel_prefix;;
open Source_block_formers;;
open Source_container_history_accepted_ctor_parameter_coverage;;
open Source_container_history_accepted_ctor_return_arity_coverage;;
open Source_container_history_accepted_ctor_value_coverage;;
open Source_container_history_accepted_recursive_installed_state;;
open Source_container_history_complete_ctor_state;;
open Source_container_history_installed_state;;
open Source_container_static_state;;
open Source_ctor_accepted_calls;;
open Source_stored_injection_law;;
open Source_stored_positive_indices;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_CONSTRUCTORS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st blocks.
   SetTheory S /\ source_blockLevelParams p /\ source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T ==>

   source_containerHistoryInstalledState S(source_consBlockCtors(source_bs_nP p1)css out)(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels p1 outs cvs)out ctx source_positiveIndexLevels p1 outs)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_blockLevelParams p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_LEVEL_PARAMS];ALL_TAC] THEN
  MP_TAC(INST[`source_positiveIndexLevels`,`iws:(kname->num)->num->num`](SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_INSTALLED_STATE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[SOURCE_CONTAINER_HISTORY_LFP_INSTALLED_STATE] THEN STRIP_TAC] THEN
  MP_TAC(INST[`source_positiveIndexLevels`,`iws:(kname->num)->num->num`](SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUE_COVERAGE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(INST[`source_positiveIndexLevels`,`iws:(kname->num)->num->num`](SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_PARAMETER_COVERAGE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(INST[`source_positiveIndexLevels`,`iws:(kname->num)->num->num`](SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_RETURN_ARITY_COVERAGE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_INJECTION_COVERAGE_APPEND;SOURCE_POSITIVE_INDEX_COVERAGE_APPEND]);;
let source_anyfuel_container_history_complete_ctor_state_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_CONSTRUCTORS",SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_CONSTRUCTORS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_complete_ctor_state_theorems;;
