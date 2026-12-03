(* Root annotations instantiate the actual closed former directly, without
   the nested N2 call. Their complete remaining type reads at the frozen
   telescope and the evaluated source parameter vector. *)
open Con_leche;;
open Source_instance_type_reading;;
open Source_stored_index_agreement;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_constants;;
open Source_resolution_reading;;
open Source_former_parameters;;
open Source_block_telescope;;
open Source_syntax;;
let SOURCE_ROOT_INSTANCE_TYPE_READING = prove
 (`!S D env cval m name cv caps args ty d phi rho base.
   source_lfpFormerEntry D env m name cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH args=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_instPisWith args(cv_type cv)=SOME ty ==>
   interp S cval env(source_readAt d ty)phi rho=
    interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`cv_type cv`;`source_lfpOwnParams D m`;
    `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;`ty:kexpr`;`d:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`]
    SOURCE_INST_PIS_RAW_READING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ASSUME `source_closedWithParams(cv_lparams cv)(cv_type cv)`) THEN REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];
      MP_TAC(ASSUME `source_closedWithParams(cv_lparams cv)(cv_type cv)`) THEN REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];
      REWRITE_TAC[GSYM(ASSUME `source_mkPis(source_lfpOwnParams D m)(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))=cv_type cv`);
       ASSUME `LENGTH(args:kexpr list)=LENGTH(source_lfpParams D)`;
       GSYM(ASSUME `LENGTH(source_lfpOwnParams D m)=LENGTH(source_lfpParams D)`);SOURCE_STRIP_MK_PIS]];DISCH_TAC] THEN
  SUBGOAL_THEN `source_constsResolve(source_lfpFrozenEnv D)
    (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `interp S cval env(source_readAt d ty)phi rho=
    interp S cval env(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list))base)`] THEN
  MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_root_instantiated_type_reading_theorems=["SOURCE_ROOT_INSTANCE_TYPE_READING",SOURCE_ROOT_INSTANCE_TYPE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT INSTANTIATED TYPE READING VERIFIED] %s\n%!" name)source_root_instantiated_type_reading_theorems;;
