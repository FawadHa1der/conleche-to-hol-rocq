(* Erasing only free-variable annotations exposes the exact fresh variables
   created by source_openPisAtFvars, including a nonzero starting depth. *)
open Con_leche;;
open Source_parameter_specialization;;
let SOURCE_OPEN_PHS = new_recursive_definition num_RECURSION
 `(!d. source_openPhs 0 d=[]) /\
  (!n d. source_openPhs(SUC n)d=CONS(EFVar d(ESort LZero))(source_openPhs n(SUC d)))`;;
let SOURCE_OPEN_PHS_LENGTH = prove
 (`!n d. LENGTH(source_openPhs n d)=n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_OPEN_PHS;LENGTH]);;
let SOURCE_OPEN_PHS_FRESH = prove
 (`!n d low. low<=d ==> ALL(\a. ?v A. a=EFVar v A /\ low<=v)(source_openPhs n d)`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_OPEN_PHS;ALL] THEN REPEAT STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC[`d:num`;`ESort LZero`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE]]);;
let SOURCE_OPEN_PIS_ERASED_VARIABLES = prove
 (`!n e d vars tail. source_openPisAtFvars n e d=SOME(vars,tail) ==>
   MAP source_eraseFVarTys vars=source_openPhs n d`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ;SOURCE_OPEN_PHS] THEN MESON_TAC[MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `more:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_OPEN_PHS] THEN
  REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`source_inst1(EFVar d A)0 B`;`tail:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_OPEN_PIS_ERASED_SPECIALIZE = prove
 (`!n e d vars tail. source_openPisAtFvars n e d=SOME(vars,tail) ==>
   source_instPisWith(source_openPhs n d)(source_eraseFVarTys e)=SOME(source_eraseFVarTys tail)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`vars:kexpr list`;`e:kexpr`]SOURCE_ERASE_SPECIALIZE) THEN
  SUBGOAL_THEN `source_instPisWith vars e=SOME tail /\ MAP source_eraseFVarTys vars=source_openPhs n d`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_SPECIALIZE;SOURCE_OPEN_PIS_ERASED_VARIABLES];
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP] THEN MESON_TAC[]]);;
let source_opened_placeholders_theorems=[
 "SOURCE_OPEN_PHS_LENGTH",SOURCE_OPEN_PHS_LENGTH;
 "SOURCE_OPEN_PHS_FRESH",SOURCE_OPEN_PHS_FRESH;
 "SOURCE_OPEN_PIS_ERASED_VARIABLES",SOURCE_OPEN_PIS_ERASED_VARIABLES;
 "SOURCE_OPEN_PIS_ERASED_SPECIALIZE",SOURCE_OPEN_PIS_ERASED_SPECIALIZE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE OPENED PLACEHOLDERS VERIFIED] %s\n%!" name)source_opened_placeholders_theorems;;
