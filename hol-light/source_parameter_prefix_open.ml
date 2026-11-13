(* Opening fresh constructor fields cannot create or destroy a canonical
   parameter prefix. The fresh field index lies beyond all parameters. *)
open Con_leche;;
open Source_nest_syntax;;
let SOURCE_PH_APP_FRESH_OPEN = prove
 (`!n b v A k e. b+n<=v ==>
   source_phApp b(source_inst1(EFVar v A)k e)n=source_phApp b e n`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_INST1;SOURCE_PH_APP] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PH_APP]);ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `b+n<=v /\ ~(v=b+n)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ADD_CLAUSES;LE_SUC_LT;LT_IMP_LE;LT_REFL];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_PH_APP] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PH_APP]) THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_INST1] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_APP_HOLE_FRESH_OPEN = prove
 (`!f b n v A k e. b+n<=v ==>
   source_appHole f b n(source_inst1(EFVar v A)k e)=source_appHole f b n e`,
  SIMP_TAC[SOURCE_APP_HOLE;SOURCE_PH_APP_FRESH_OPEN]);;
let source_parameter_prefix_open_theorems=[
 "SOURCE_PH_APP_FRESH_OPEN",SOURCE_PH_APP_FRESH_OPEN;
 "SOURCE_APP_HOLE_FRESH_OPEN",SOURCE_APP_HOLE_FRESH_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER PREFIX OPEN VERIFIED] %s\n%!" name)source_parameter_prefix_open_theorems;;
