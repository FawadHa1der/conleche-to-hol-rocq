(* Actual target-class comparison confines its parameter expressions to
   the original parameter opening, so moving later fields leaves them fixed. *)
open Con_leche;;
open Source_target_parameter_runs;;
open Source_opening_renaming;;
let SOURCE_TARGET_CHECKS_BOUNDS = prove
 (`!xs ys r env d absM pfvs.
   ALL2(source_targetParameterCheck r env d absM pfvs)xs ys ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(pfvs:kexpr list))ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  REWRITE_TAC[ALL2;ALL;SOURCE_TARGET_PARAMETER_CHECK] THEN ASM_MESON_TAC[]);;
let SOURCE_TARGET_CLASS_PARAMETER_BOUNDS = prove
 (`!r env p tys pfvs us xs ls ys.
   source_targetClassMatch r env p tys pfvs us xs ls ys=INR T ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(pfvs:kexpr list))ys`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`pfvs:kexpr list`;
    `us:klevel list`;`xs:kexpr list`;`ls:klevel list`;`ys:kexpr list`]SOURCE_TARGET_CLASS_CHECKS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_TARGET_CHECKS_BOUNDS]);;
let SOURCE_TARGET_CLASS_PARAMETERS_RENAMED = prove
 (`!r env p tys pfvs us xs ls ys a b.
   source_targetClassMatch r env p tys pfvs us xs ls ys=INR T /\ LENGTH(pfvs:kexpr list)<=a ==>
   MAP(source_renameFree(source_moveIndex a b))ys=MAP source_eraseFVarTys ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(pfvs:kexpr list))ys` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_CLASS_PARAMETER_BOUNDS];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_MOVE_BELOW_ERASE THEN ASM_MESON_TAC[LE_TRANS]);;
let source_target_parameter_bounds_theorems=[
 "SOURCE_TARGET_CHECKS_BOUNDS",SOURCE_TARGET_CHECKS_BOUNDS;
 "SOURCE_TARGET_CLASS_PARAMETER_BOUNDS",SOURCE_TARGET_CLASS_PARAMETER_BOUNDS;
 "SOURCE_TARGET_CLASS_PARAMETERS_RENAMED",SOURCE_TARGET_CLASS_PARAMETERS_RENAMED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET PARAMETER BOUNDS VERIFIED] %s\n%!" name)source_target_parameter_bounds_theorems;;
