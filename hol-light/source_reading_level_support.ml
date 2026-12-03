(* Reading erases free-variable annotations but preserves all universe
   parameters in the actual expression, through generated binders. *)
open Con_leche;;
open Source_parameters;;
open Source_reading_telescope;;
let SOURCE_PARAMS_READING = prove
 (`!e ks d k. source_exprParams ks e ==> source_exprParams ks(source_closeN d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLOSEN;SOURCE_EXPR_PARAMS] THEN MESON_TAC[]);;
let SOURCE_PARAMS_READING_DEPTH = prove
 (`!e ks d k d' k'. source_exprParams ks(source_closeN d k e) <=>
   source_exprParams ks(source_closeN d' k' e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLOSEN;SOURCE_EXPR_PARAMS] THEN MESON_TAC[]);;
let SOURCE_PARAMS_READING_ABSTRACT = prove
 (`!e ks i k d depth. source_exprParams ks(source_closeN d depth(source_abstract1 i k e)) <=>
   source_exprParams ks(source_closeN d depth e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_CLOSEN;SOURCE_EXPR_PARAMS] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CLOSEN;SOURCE_EXPR_PARAMS]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_PARAMS_READING_TELESCOPE = prove
 (`!fs ks d k body. source_exprParams ks(source_readAt d(source_closeTelescope fs k body)) <=>
   ALL(\e. source_exprParams ks(source_readAt 0 e))fs /\ source_exprParams ks(source_readAt 0 body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLOSE_TELESCOPE;ALL] THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MESON_TAC[SOURCE_PARAMS_READING_DEPTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_EXPR_PARAMS;
    SOURCE_PARAMS_READING_ABSTRACT] THEN
  ONCE_REWRITE_TAC[SPECL[`source_closeTelescope t(SUC k)body`;`ks:kname list`;`d:num`;`SUC 0`;`d:num`;`0`]SOURCE_PARAMS_READING_DEPTH] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[SOURCE_READ_AT;SOURCE_PARAMS_READING_DEPTH]);;
let SOURCE_PARAMS_READING_APPS = prove
 (`!args ks d f. source_exprParams ks(source_readAt d(mkAppN f args)) <=>
   source_exprParams ks(source_readAt d f) /\ ALL(\e. source_exprParams ks(source_readAt d e))args`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN;ALL] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_EXPR_PARAMS] THEN MESON_TAC[]);;
let source_reading_level_support_theorems=[
 "SOURCE_PARAMS_READING",SOURCE_PARAMS_READING;
 "SOURCE_PARAMS_READING_DEPTH",SOURCE_PARAMS_READING_DEPTH;
 "SOURCE_PARAMS_READING_ABSTRACT",SOURCE_PARAMS_READING_ABSTRACT;
 "SOURCE_PARAMS_READING_TELESCOPE",SOURCE_PARAMS_READING_TELESCOPE;
 "SOURCE_PARAMS_READING_APPS",SOURCE_PARAMS_READING_APPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READING LEVEL SUPPORT VERIFIED] %s\n%!" name)source_reading_level_support_theorems;;
