(* Free-variable restoration depends on indices, so erasing input
   annotations cannot change its erased result. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_target_params;;
let SOURCE_RESTORATION_ERASE_INPUT = prove
 (`!e f. source_eraseFVarTys(source_replaceFVars f(source_eraseFVarTys e))=
   source_eraseFVarTys(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN X_GEN_TAC `f:num->kexpr option` THEN
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
    STRUCT_CASES_TAC(ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[]]);;
let SOURCE_RESTORATION_ERASE_CONGRUENCE = prove
 (`!f a b. source_eraseFVarTys a=source_eraseFVarTys b ==>
   source_eraseFVarTys(source_replaceFVars f a)=source_eraseFVarTys(source_replaceFVars f b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(AP_TERM `\e:kexpr. source_eraseFVarTys(source_replaceFVars f e)`
    (ASSUME `source_eraseFVarTys a=source_eraseFVarTys b`)) THEN
  BETA_TAC THEN REWRITE_TAC[SOURCE_RESTORATION_ERASE_INPUT]);;
let source_restoration_erasure_congruence_theorems=[
 "SOURCE_RESTORATION_ERASE_INPUT",SOURCE_RESTORATION_ERASE_INPUT;
 "SOURCE_RESTORATION_ERASE_CONGRUENCE",SOURCE_RESTORATION_ERASE_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORATION ERASURE CONGRUENCE VERIFIED] %s\n%!" name)source_restoration_erasure_congruence_theorems;;
