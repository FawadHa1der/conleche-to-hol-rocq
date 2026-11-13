(* The raw return-prefix observation is unchanged throughout telescope
   opening, independently of the freshly chosen field depth. *)
open Con_leche;;
open Source_return_prefix;;
open Source_ctor_opened_tail;;
let SOURCE_PI_RESULT_NONPI = prove
 (`!e. (!A B. ~(e=EForall A B)) ==> source_piResult e=e`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PI_RESULT;distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_PI_PREFIX_FRESH_OPEN = prove
 (`!e np v A k. np<=v ==>
   source_returnPrefix np(source_piResult(source_inst1(EFVar v A)k e))=
   source_returnPrefix np(source_piResult e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_SIMP_TAC[SOURCE_PI_RESULT_NONPI;SOURCE_NONPI_OPEN;distinctness "kexpr"] THEN
  TRY(MATCH_MP_TAC SOURCE_RETURN_PREFIX_FRESH_OPEN THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_PI_RESULT] THEN ASM_MESON_TAC[]);;
let SOURCE_OPEN_PIS_RETURN_PREFIX = prove
 (`!n e d vars tail np. np<=d /\ source_openPisAtFvars n e d=SOME(vars,tail) ==>
   source_returnPrefix np(source_piResult tail)=source_returnPrefix np(source_piResult e)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `np<=SUC d` ASSUME_TAC THENL [ASM_REWRITE_TAC[LE];ALL_TAC] THEN
  SUBGOAL_THEN `source_returnPrefix np(source_piResult tail)=
    source_returnPrefix np(source_piResult(source_inst1(EFVar d A)0 B))` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`SUC d`;`more:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_PI_RESULT] THEN ASM_MESON_TAC[SOURCE_PI_PREFIX_FRESH_OPEN]);;
let SOURCE_NEST_RES_PI_RESULT = prove
 (`!e. source_nestResHead e ==> source_piResult e=e`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_RES_HEAD;getAppFn;SOURCE_PI_RESULT]);;
let source_telescope_return_prefix_theorems=[
 "SOURCE_PI_RESULT_NONPI",SOURCE_PI_RESULT_NONPI;
 "SOURCE_PI_PREFIX_FRESH_OPEN",SOURCE_PI_PREFIX_FRESH_OPEN;
 "SOURCE_OPEN_PIS_RETURN_PREFIX",SOURCE_OPEN_PIS_RETURN_PREFIX;
 "SOURCE_NEST_RES_PI_RESULT",SOURCE_NEST_RES_PI_RESULT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TELESCOPE RETURN PREFIX VERIFIED] %s\n%!" name)source_telescope_return_prefix_theorems;;
