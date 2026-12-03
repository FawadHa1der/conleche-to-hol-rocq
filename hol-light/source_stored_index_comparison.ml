(* Successful actual list comparison is exact for fitted stored indices;
   declared former grading discharges proof-point ambiguity internally. *)
open Con_leche;;
open Source_stored_index_equality;;
open Source_semantic_services;;
let SOURCE_LFP_FITTED_INDEX_COMPARE = prove
 (`!S D env cval m n cv caps psi base values phi rho r d Gamma xs ys.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpOwnParams D m)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(source_consValues values base)(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(source_consValues values base)(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)ys) /\
   GSat S cval env Gamma phi rho /\
   ALL(source_compareReady S cval env phi d Gamma rho)xs /\
   ALL(source_compareReady S cval env phi d Gamma rho)ys /\ source_defEqList r env d xs ys=INR T ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_INDEX_WEAK_EQUAL THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`psi:kname->num`;`base:num->V`;`values:V list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_COMPARE_VALUES THEN EXISTS_TAC `Gamma:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LIST_CALLS THEN EXISTS_TAC `r:source_calls` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND]);;
let source_stored_index_comparison_theorems=["SOURCE_LFP_FITTED_INDEX_COMPARE",SOURCE_LFP_FITTED_INDEX_COMPARE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED INDEX COMPARISON VERIFIED] %s\n%!" name)source_stored_index_comparison_theorems;;
