(* Stored native data move through the actual recursor fold.  The only
   semantic transport input is the graded transfer produced by recursor
   model construction; expansion scope and exact readings are derived. *)
open Con_leche;;
open Source_container_supported_transfer;;
open Source_container_static_state;;
open Source_container_lfp_state;;
open Source_rec_container_scope;;
open Source_rec_value_lookup;;
open Source_former_values;;
open Source_former_fold;;
let SOURCE_CONTAINER_RECS_INSTALLED_COMPANIONS = prove
 (`!S env cval blocks rows find p i w.
   source_lfpContainerSupportedState S env cval blocks /\
   source_lfpContainerStaticState S cval env blocks /\
   source_formersFresh env(MAP FST rows) /\
   GradedTransfer S cval env(source_recReadings rows i w cval)
    (source_consBlockRecsT find p i rows env) ==>
   source_lfpContainerSupportedState S(source_consBlockRecsT find p i rows env)
    (source_recReadings rows i w cval)blocks /\
   source_lfpContainerStaticState S(source_recReadings rows i w cval)
    (source_consBlockRecsT find p i rows env)blocks /\
   source_retainedNames cval env(source_recReadings rows i w cval)
    (source_consBlockRecsT find p i rows env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_recReadings rows i w cval)
    (source_consBlockRecsT find p i rows env)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECS_RETAINED_READINGS THEN
    MP_TAC(ASSUME `source_formersFresh env(MAP FST(rows:(constant_val#source_target_major#kexpr list)list))`) THEN
    REWRITE_TAC[SOURCE_FORMERS_FRESH;ALL_MAP] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posExpansionScope(source_consBlockRecsT find p i rows env)blocks []`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECS_CONTAINER_EXPANSION_SCOPE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `source_lfpContainerSupportedState S env cval blocks`) THEN
    REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
      SOURCE_LFP_CONTAINER_FORMER_STATE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CONTAINER_SUPPORTED_TRANSFER THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_STATIC_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;
let source_container_history_final_companions_theorems=[
 "SOURCE_CONTAINER_RECS_INSTALLED_COMPANIONS",SOURCE_CONTAINER_RECS_INSTALLED_COMPANIONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER FINAL COMPANIONS VERIFIED] %s\n%!" name)source_container_history_final_companions_theorems;;
