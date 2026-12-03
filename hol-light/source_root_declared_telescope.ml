(* The exact stored former telescope is supported by its declared
   universes. Only its interpretation is transported; index packing is
   always evaluated at the caller's selected declared valuation. *)
open Con_leche;;
open Source_container_instance_telescope;;
open Source_stored_lfp_signature;;
open Source_level_support;;
open Source_former_parameters;;
open Source_constants;;
let SOURCE_ROOT_DECLARED_TELESCOPE_READING = prove
 (`!S D env cval readingEnv m name cv caps phi rootPhi rho.
   source_lfpFormerEntry D env m name cv caps /\ cv_lparams cv=source_lfpLparams D /\
   rootPhi=Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D)) ==>
   interp S cval readingEnv(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))phi rho=
   interp S cval readingEnv(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))rootPhi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exprParams(source_lfpLparams D)
    (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_LFP_FORMER_ENTRY]
     (ASSUME `source_lfpFormerEntry D env m name cv caps`)) THEN STRIP_TAC THEN
    MP_TAC(ASSUME `source_closedWithParams(cv_lparams cv)(cv_type cv)`) THEN
    ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis(source_lfpOwnParams D m)
      (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))=cv_type cv`)] THEN
    REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS;ASSUME `cv_lparams cv=source_lfpLparams D`] THEN
    MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`readingEnv:kenv`;`phi:kname->num`;`source_lfpLparams D`;
   `MAP LParam(source_lfpLparams D)`;`rho:num->V`]INTERP_INSTL) THEN
  ASM_SIMP_TAC[SOURCE_EXPR_IDENTITY]);;
let source_root_declared_telescope_theorems=["SOURCE_ROOT_DECLARED_TELESCOPE_READING",SOURCE_ROOT_DECLARED_TELESCOPE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT DECLARED TELESCOPE VERIFIED] %s\n%!" name)source_root_declared_telescope_theorems;;
