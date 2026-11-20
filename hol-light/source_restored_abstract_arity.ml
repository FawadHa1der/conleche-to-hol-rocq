(* Abstracting a fresh telescope variable preserves the named restored leaf
   and its argument count, including the reconstructed product branch. *)
open Con_leche;;
open Source_hole_restored_arity;;
open Source_iota;;
let SOURCE_RESTORED_ABSTRACT_ARGS = prove
 (`!e f d k. f d=NONE ==>
   LENGTH(getAppArgs(source_replaceFVars f(source_abstract1 d k e)))=
   LENGTH(getAppArgs(source_replaceFVars f e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_SIMP_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS;getAppArgs;LENGTH_APPEND;LENGTH] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;getAppArgs]));;
let SOURCE_RESTORED_ABSTRACT_HEAD = prove
 (`!e f d k n us. f d=NONE /\ getAppFn(source_replaceFVars f e)=EConst n us ==>
   getAppFn(source_replaceFVars f(source_abstract1 d k e))=EConst n us`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS;getAppFn;distinctness "kexpr"] THEN
  REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;getAppFn;distinctness "kexpr"]) THEN
  UNDISCH_TAC `getAppFn(match f a0 with SOME x -> x | NONE -> EFVar a0 a1)=EConst n us` THEN
  ASM_REWRITE_TAC[getAppFn;distinctness "kexpr"]);;
let SOURCE_RESTORED_ABSTRACT_PI_ARGS = prove
 (`!e f d k. f d=NONE ==>
   LENGTH(getAppArgs(source_piResult(source_replaceFVars f(source_abstract1 d k e))))=
   LENGTH(getAppArgs(source_piResult(source_replaceFVars f e)))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_SIMP_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT;getAppArgs;LENGTH_APPEND;LENGTH] THEN
  ASM_SIMP_TAC[SOURCE_RESTORED_ABSTRACT_ARGS] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT;getAppArgs]));;
let SOURCE_RESTORED_ABSTRACT_PI_HEAD = prove
 (`!e f d k n us. f d=NONE /\ getAppFn(source_piResult(source_replaceFVars f e))=EConst n us ==>
   getAppFn(source_piResult(source_replaceFVars f(source_abstract1 d k e)))=EConst n us`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"] THEN
  REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"]) THEN
  TRY(UNDISCH_TAC `getAppFn(source_piResult(match f a0 with SOME x -> x | NONE -> EFVar a0 a1))=EConst n us` THEN
    ASM_REWRITE_TAC[SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"]) THEN
  ASM_MESON_TAC[SOURCE_RESTORED_ABSTRACT_HEAD]);;
let SOURCE_RESTORED_ABSTRACT_HEAD_REVERSE = prove
 (`!e f d k n us. f d=NONE /\
   getAppFn(source_replaceFVars f(source_abstract1 d k e))=EConst n us ==>
   getAppFn(source_replaceFVars f e)=EConst n us`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS;getAppFn;distinctness "kexpr"] THEN
  REWRITE_TAC[COND_RAND;COND_RATOR;SOURCE_REPLACE_FVARS;getAppFn;distinctness "kexpr"] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;getAppFn;distinctness "kexpr"]) THEN
  MESON_TAC[]);;
let SOURCE_RESTORED_ABSTRACT_PI_HEAD_REVERSE = prove
 (`!e f d k n us. f d=NONE /\
   getAppFn(source_piResult(source_replaceFVars f(source_abstract1 d k e)))=EConst n us ==>
   getAppFn(source_piResult(source_replaceFVars f e))=EConst n us`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"] THEN
  REWRITE_TAC[COND_RAND;COND_RATOR;SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT;getAppFn;distinctness "kexpr"]) THEN
  ASM_MESON_TAC[SOURCE_RESTORED_ABSTRACT_HEAD_REVERSE]);;
let source_restored_abstract_arity_theorems=[
 "SOURCE_RESTORED_ABSTRACT_ARGS",SOURCE_RESTORED_ABSTRACT_ARGS;
 "SOURCE_RESTORED_ABSTRACT_HEAD",SOURCE_RESTORED_ABSTRACT_HEAD;
 "SOURCE_RESTORED_ABSTRACT_PI_ARGS",SOURCE_RESTORED_ABSTRACT_PI_ARGS;
 "SOURCE_RESTORED_ABSTRACT_PI_HEAD",SOURCE_RESTORED_ABSTRACT_PI_HEAD;
 "SOURCE_RESTORED_ABSTRACT_HEAD_REVERSE",SOURCE_RESTORED_ABSTRACT_HEAD_REVERSE;
 "SOURCE_RESTORED_ABSTRACT_PI_HEAD_REVERSE",SOURCE_RESTORED_ABSTRACT_PI_HEAD_REVERSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED ABSTRACT ARITY VERIFIED] %s\n%!" name)source_restored_abstract_arity_theorems;;
