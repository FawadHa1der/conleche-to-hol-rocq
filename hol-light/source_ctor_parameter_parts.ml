(* The named constructor uses precisely the raw parameter fields selected
   by its successful source telescope split. *)
open Con_leche;;
open Source_former_parameters;;
let SOURCE_STRIP_PIS_PREFIX = prove
 (`!n e fs rest. source_stripPis n e=SOME(fs,rest) ==>
   source_take n(FST(source_piBinders e))=fs`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_STRIP_PIS;injectivity "option";PAIR_EQ;SOURCE_TAKE_ZERO] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fs=CONS a0(FST(q:kexpr list#kexpr))` SUBST1_TAC THENL
   [ASM_MESON_TAC[PAIR_EQ];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;SOURCE_TAKE;NOT_SUC;SUC_SUB1;FST] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SND(q:kexpr list#kexpr)` THEN ASM_REWRITE_TAC[PAIR]);;
let SOURCE_CTOR_PARAMETER_FIELDS = prove
 (`!np cv fs rest. source_stripPis np(cv_type cv)=SOME(fs,rest) ==> source_formerParameters np cv=fs`,
  REWRITE_TAC[SOURCE_FORMER_PARAMETERS] THEN MESON_TAC[SOURCE_STRIP_PIS_PREFIX]);;
let source_ctor_parameter_parts_theorems=[
 "SOURCE_STRIP_PIS_PREFIX",SOURCE_STRIP_PIS_PREFIX;
 "SOURCE_CTOR_PARAMETER_FIELDS",SOURCE_CTOR_PARAMETER_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR PARAMETER PARTS VERIFIED] %s\n%!" name)source_ctor_parameter_parts_theorems;;
