(* Opening source telescopes preserves the final application's arity and
   any already identified free-variable member head. *)
open Con_leche;;
open Source_telescope_return_prefix;;
let SOURCE_PI_ARGS_OPEN = prove
 (`!e v A k. LENGTH(getAppArgs(source_piResult(source_inst1(EFVar v A)k e)))=
   LENGTH(getAppArgs(source_piResult e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  SIMP_TAC[SOURCE_PI_RESULT_NONPI;SOURCE_NONPI_OPEN;distinctness "kexpr"] THEN
  REWRITE_TAC[SOURCE_FVAR_INST_APP_ARGS;LENGTH_MAP] THEN
  ASM_REWRITE_TAC[SOURCE_INST1;SOURCE_PI_RESULT]);;
let SOURCE_PI_HEAD_OPEN = prove
 (`!e v A k i ty. getAppFn(source_piResult e)=EFVar i ty ==>
   getAppFn(source_piResult(source_inst1(EFVar v A)k e))=EFVar i ty`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_SIMP_TAC[SOURCE_PI_RESULT_NONPI;SOURCE_NONPI_OPEN;distinctness "kexpr"] THEN
  REWRITE_TAC[SOURCE_FVAR_INST_APP_HEAD] THEN
  ASM_REWRITE_TAC[SOURCE_INST1;SOURCE_PI_RESULT] THEN ASM_MESON_TAC[SOURCE_PI_RESULT;SOURCE_INST1]);;
let SOURCE_OPEN_PIS_RETURN_ARITY = prove
 (`!n e d vars tail. source_openPisAtFvars n e d=SOME(vars,tail) ==>
   LENGTH(getAppArgs(source_piResult tail))=LENGTH(getAppArgs(source_piResult e))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(getAppArgs(source_piResult tail))=
    LENGTH(getAppArgs(source_piResult(source_inst1(EFVar d A)0 B)))` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`SUC d`;`more:kexpr list`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_PI_ARGS_OPEN;SOURCE_PI_RESULT]]);;
let SOURCE_OPEN_PIS_RETURN_HEAD = prove
 (`!n e d vars tail i ty. source_openPisAtFvars n e d=SOME(vars,tail) /\
   getAppFn(source_piResult e)=EFVar i ty ==> getAppFn(source_piResult tail)=EFVar i ty`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_PI_HEAD_OPEN THEN ASM_MESON_TAC[SOURCE_PI_RESULT]);;
let source_telescope_return_shape_theorems=[
 "SOURCE_PI_ARGS_OPEN",SOURCE_PI_ARGS_OPEN;
 "SOURCE_PI_HEAD_OPEN",SOURCE_PI_HEAD_OPEN;
 "SOURCE_OPEN_PIS_RETURN_ARITY",SOURCE_OPEN_PIS_RETURN_ARITY;
 "SOURCE_OPEN_PIS_RETURN_HEAD",SOURCE_OPEN_PIS_RETURN_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TELESCOPE RETURN SHAPE VERIFIED] %s\n%!" name)source_telescope_return_shape_theorems;;
