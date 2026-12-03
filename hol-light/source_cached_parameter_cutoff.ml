(* Logical value of Expr's computed hasLP field. Runtime storage of that
   computed field is a separate compiler/runtime correspondence boundary. *)
open Con_leche;;
open Source_parameters;;
open Source_bool_dag_memo;;
let SOURCE_LEVEL_PARAMS_MONO = prove
 (`!u before after. (!n. MEM n before ==> MEM n after) /\ source_levelParams before u ==>
   source_levelParams after u`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LEVEL_PARAMS] THEN ASM_MESON_TAC[]);;
let SOURCE_EXPR_PARAMS_MONO = prove
 (`!e before after. (!n. MEM n before ==> MEM n after) /\ source_exprParams before e ==>
   source_exprParams after e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_EXPR_PARAMS;GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_LEVEL_PARAMS_MONO]);;
let SOURCE_EXPR_HAS_LP = new_definition
 `source_exprHasLP e <=> ~source_exprParams [] e`;;
let SOURCE_EXPR_NO_LP_PARAMS = prove
 (`!e ps. ~source_exprHasLP e ==> source_exprParams ps e`,
  REWRITE_TAC[SOURCE_EXPR_HAS_LP] THEN MESON_TAC[SOURCE_EXPR_PARAMS_MONO;MEM]);;
let SOURCE_PARAMS_ENTER = new_definition
 `source_paramsEnter (ps:kname list) exclusive key node rec memo =
   if source_exprHasLP node then source_guardEnter exclusive key node rec memo else(T,memo)`;;
let SOURCE_PARAMS_ENTER_CORRECT = prove
 (`!ps exclusive key node rec memo.
   source_boolMemoGood(\e depth. source_exprParams ps e)memo /\
   source_boolResultOK(\e depth. source_exprParams ps e)(source_exprParams ps node)(rec memo) ==>
   source_boolResultOK(\e depth. source_exprParams ps e)(source_exprParams ps node)
    (source_paramsEnter ps exclusive key node rec memo)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARAMS_ENTER] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPEC `\e:kexpr depth:num. source_exprParams ps e` SOURCE_GUARD_ENTER_CORRECT)) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_EXPR_NO_LP_PARAMS;SOURCE_BOOL_RESULT_PAIR]]);;
let source_cached_parameter_cutoff_theorems=[
 "SOURCE_LEVEL_PARAMS_MONO",SOURCE_LEVEL_PARAMS_MONO;
 "SOURCE_EXPR_PARAMS_MONO",SOURCE_EXPR_PARAMS_MONO;
 "SOURCE_EXPR_NO_LP_PARAMS",SOURCE_EXPR_NO_LP_PARAMS;
 "SOURCE_PARAMS_ENTER_CORRECT",SOURCE_PARAMS_ENTER_CORRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PARAMETER CUTOFF VERIFIED] %s\n%!" name)source_cached_parameter_cutoff_theorems;;
