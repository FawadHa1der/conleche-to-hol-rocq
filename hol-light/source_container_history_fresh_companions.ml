(* Fresh entries outside the former/constructor namespace retain every
   stored container reading and static companion exactly. *)
open Con_leche;;
open Source_container_history_installed_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_container_supported_transfer;;
open Source_noncontainer_retention;;
open Source_history_fresh;;
open Source_builtin_transfer;;
open Recursor_transfer;;
let SOURCE_CONTAINER_HISTORY_FRESH_COMPANIONS = prove
 (`!S env cval ci value blocks.
   source_containerHistoryInstalledState S env cval blocks /\ Env_find env(ci_name ci)=NONE /\
   ~(?cv caps. ci=CIIndAll cv caps) /\ ~(?cv np nf. ci=CICtor cv np nf) ==>
   source_lfpContainerSupportedState S(MK_env(CONS ci(env_consts env))(env_tables env))
    (extend_cval(ci_name ci)value cval)blocks /\
   source_lfpContainerStaticState S(extend_cval(ci_name ci)value cval)
    (MK_env(CONS ci(env_consts env))(env_tables env))blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env(extend_cval(ci_name ci)value cval)
    (MK_env(CONS ci(env_consts env))(env_tables env))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETAINED_NAMES_FRESH];ALL_TAC] THEN
  SUBGOAL_THEN `source_posExpansionScope env blocks []` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpContainerSupportedState S env cval blocks`) THEN
    REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
     SOURCE_LFP_CONTAINER_FORMER_STATE] THEN MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CONTAINER_SUPPORTED_TRANSFER THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
    ASM_SIMP_TAC[GRADED_TRANSFER_FRESH] THEN MATCH_MP_TAC SOURCE_NONCONTAINER_EXPANSION_SCOPE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_STATIC_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[]]);;
let source_container_history_fresh_companions_theorems=[
 "SOURCE_CONTAINER_HISTORY_FRESH_COMPANIONS",SOURCE_CONTAINER_HISTORY_FRESH_COMPANIONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE HISTORY COMPANIONS VERIFIED] %s\n%!" name)source_container_history_fresh_companions_theorems;;
