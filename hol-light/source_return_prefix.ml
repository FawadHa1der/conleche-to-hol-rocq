(* Recognize the original parameter prefix of a constructor return. Fresh
   field openings preserve this exact source phApp computation. *)
open Con_leche;;
open Source_parameter_prefix_open;;
open Source_shift_bulk;;
let SOURCE_RETURN_PREFIX = new_definition
 `source_returnPrefix np e=source_phApp 0(mkAppN(getAppFn e)(source_take np(getAppArgs e)))np`;;
let SOURCE_FVAR_INST_APP_HEAD = prove
 (`!e v A k. getAppFn(source_inst1(EFVar v A)k e)=source_inst1(EFVar v A)k(getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;getAppFn] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[getAppFn]) THEN MESON_TAC[]);;
let SOURCE_FVAR_INST_APP_ARGS = prove
 (`!e v A k. getAppArgs(source_inst1(EFVar v A)k e)=MAP(source_inst1(EFVar v A)k)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;getAppArgs;MAP;MAP_APPEND] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[getAppArgs]) THEN MESON_TAC[]);;
let SOURCE_INST_MKAPPN = prove
 (`!args v k f. source_inst1 v k(mkAppN f args)=mkAppN(source_inst1 v k f)(MAP(source_inst1 v k)args)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;SOURCE_INST1;MAP]);;
let SOURCE_RETURN_PREFIX_FRESH_OPEN = prove
 (`!np v A k e. np<=v ==> source_returnPrefix np(source_inst1(EFVar v A)k e)=source_returnPrefix np e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_RETURN_PREFIX;SOURCE_FVAR_INST_APP_HEAD;SOURCE_FVAR_INST_APP_ARGS;SOURCE_TAKE_MAP;GSYM SOURCE_INST_MKAPPN] THEN
  MATCH_MP_TAC SOURCE_PH_APP_FRESH_OPEN THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let source_return_prefix_theorems=[
 "SOURCE_FVAR_INST_APP_HEAD",SOURCE_FVAR_INST_APP_HEAD;
 "SOURCE_FVAR_INST_APP_ARGS",SOURCE_FVAR_INST_APP_ARGS;
 "SOURCE_INST_MKAPPN",SOURCE_INST_MKAPPN;
 "SOURCE_RETURN_PREFIX_FRESH_OPEN",SOURCE_RETURN_PREFIX_FRESH_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RETURN PREFIX VERIFIED] %s\n%!" name)source_return_prefix_theorems;;
