(* Executed list comparison determines values in a common graded
   dependent telescope. Proof-valued entries are handled by its type. *)
open Con_leche;;
open Source_spine_weak_equal;;
open Source_iota_fit;;
open Source_semantic_services;;
let SOURCE_FITTED_DEFEQ_LIST = prove
 (`!S cval env phi r d Gamma rho xs ys fcval fenv psi base fs.
   SetTheory S /\ source_callsSound S cval env phi r /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)xs /\
   ALL(source_iotaGood S cval env phi d Gamma rho)ys /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)xs /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)ys /\
   source_defEqList r env d xs ys=INR T /\
   source_goodFields S fcval fenv psi base fs /\
   source_spineFit S fcval fenv psi base fs(MAP(\a. interp S cval env(source_readAt d a)phi rho)xs) /\
   source_spineFit S fcval fenv psi base fs(MAP(\a. interp S cval env(source_readAt d a)phi rho)ys) ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt d a)phi rho)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_GOOD_SPINE_WEAK_EQUAL THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`S:st_ops`;`fcval:kname->(kname->num)->V`;`fenv:kenv`;
    `psi:kname->num`;`base:num->V`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_COMPARE_VALUES THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LIST_CALLS THEN EXISTS_TAC `r:source_calls` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND];
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_COMPARE_READY] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD]]);;
let source_fitted_defeq_list_theorems=["SOURCE_FITTED_DEFEQ_LIST",SOURCE_FITTED_DEFEQ_LIST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED DEFEQ LIST VERIFIED] %s\n%!" name)source_fitted_defeq_list_theorems;;
