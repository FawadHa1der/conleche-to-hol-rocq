(* Canonical opening and variable-context reading preserve the actual
   declarations' universe support, including binder annotations. *)
open Con_leche;;
open Source_parameters;;
open Source_block_telescope;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_crest_level_parameters;;
open Source_variable_context;;
open Source_hole_telescope;;
open Source_syntax;;
open Source_hoist_adequacy;;
open Source_parameter_comparison;;
let SOURCE_OPEN_PIS_EXPR_PARAMS = prove
 (`!n e d vars body ks. source_exprParams ks e /\
   source_openPisAtFvars n e d=SOME(vars,body) ==>
   ALL(source_exprParams ks)vars /\ source_exprParams ks body`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    MESON_TAC[ALL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "open_ih") THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exprParams ks A /\ source_exprParams ks B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_EXPR_PARAMS];ALL_TAC] THEN
  USE_THEN "open_ih"(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;
    `more:kexpr list`;`body:kexpr`;`ks:kname list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_INST1_EXPR_PARAMS THEN ASM_REWRITE_TAC[SOURCE_EXPR_PARAMS];
      FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC THEN ASM_REWRITE_TAC[ALL;SOURCE_EXPR_PARAMS]]);;
let SOURCE_FVAR_TYPE_EXPR_PARAMS = prove
 (`!e ks. source_exprParams ks e ==> source_exprParams ks(source_fvarTypeD e)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FVAR_TYPE;SOURCE_EXPR_PARAMS] THEN MESON_TAC[]);;
let SOURCE_READ_FIELDS_EXPR_PARAMS = prove
 (`!fs ks d. ALL(source_exprParams ks)fs ==>
   ALL(source_exprParams ks)(source_readFields d fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_READ_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_EXPR_PARAMS THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_VARIABLE_CONTEXT_EXPR_PARAMS = prove
 (`!vars ks. ALL(source_exprParams ks)vars ==>
   ALL(source_exprParams ks)(source_variableContext vars)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_VARIABLE_CONTEXT;SOURCE_ALL_REVERSE] THEN
  MATCH_MP_TAC SOURCE_READ_FIELDS_EXPR_PARAMS THEN
  UNDISCH_TAC `ALL(source_exprParams ks)vars` THEN
  REWRITE_TAC[ALL_MAP;GSYM ALL_MEM;o_DEF] THEN MESON_TAC[SOURCE_FVAR_TYPE_EXPR_PARAMS]);;
let source_opened_context_levels_theorems=[
 "SOURCE_OPEN_PIS_EXPR_PARAMS",SOURCE_OPEN_PIS_EXPR_PARAMS;
 "SOURCE_FVAR_TYPE_EXPR_PARAMS",SOURCE_FVAR_TYPE_EXPR_PARAMS;
 "SOURCE_READ_FIELDS_EXPR_PARAMS",SOURCE_READ_FIELDS_EXPR_PARAMS;
 "SOURCE_VARIABLE_CONTEXT_EXPR_PARAMS",SOURCE_VARIABLE_CONTEXT_EXPR_PARAMS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OPENED CONTEXT LEVELS VERIFIED] %s\n%!" name)source_opened_context_levels_theorems;;
