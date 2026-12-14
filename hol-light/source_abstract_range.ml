(* Kernel.ExprOps.abstractRange, including the untouched fvar annotation.
   This is the logical expression operation; pointer/DAG sharing is separate. *)
open Con_leche;;
open Source_syntax;;
let SOURCE_ABSTRACT_RANGE = new_recursive_definition expr_RECURSION
 `(!d k c i. source_abstractRange d k c(EBVar i)=EBVar i) /\
  (!d k c i ty. source_abstractRange d k c(EFVar i ty)=
    if d<=i /\ i<d+k then EBVar(c+((d+k)-1-i)) else EFVar i ty) /\
  (!d k c u. source_abstractRange d k c(ESort u)=ESort u) /\
  (!d k c n us. source_abstractRange d k c(EConst n us)=EConst n us) /\
  (!d k c f a. source_abstractRange d k c(EApp f a)=
    EApp(source_abstractRange d k c f)(source_abstractRange d k c a)) /\
  (!d k c ty body. source_abstractRange d k c(ELam ty body)=
    ELam(source_abstractRange d k c ty)(source_abstractRange d k(SUC c)body)) /\
  (!d k c ty body. source_abstractRange d k c(EForall ty body)=
    EForall(source_abstractRange d k c ty)(source_abstractRange d k(SUC c)body)) /\
  (!d k c ty value body. source_abstractRange d k c(ELet ty value body)=
    ELet(source_abstractRange d k c ty)(source_abstractRange d k c value)
      (source_abstractRange d k(SUC c)body)) /\
  (!d k c l. source_abstractRange d k c(ELit l)=ELit l) /\
  (!d k c sn i e. source_abstractRange d k c(EProj sn i e)=
    EProj sn i(source_abstractRange d k c e))`;;
let SOURCE_ABSTRACT_RANGE_ZERO = prove
 (`!e d c. source_abstractRange d 0 c e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_ABSTRACT_RANGE;ADD_CLAUSES;ARITH_RULE `~(d<=i /\ i<d)`]);;
let SOURCE_ABSTRACT_RANGE_SINGLE = prove
 (`!e d c. source_abstractRange d 1 c e=source_abstract1 d c e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_ABSTRACT_RANGE;SOURCE_ABSTRACT1;
    ARITH_RULE `d<=i /\ i<d+1 <=> i=d`] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `(d+1)-1-d=0`;ADD_CLAUSES]));;
let SOURCE_ABSTRACT_RANGE_SUCCESSOR = prove
 (`!e d k c. source_abstractRange d(SUC k)c e=
   source_abstractRange d k(SUC c)(source_abstract1(d+k)c e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_ABSTRACT_RANGE;SOURCE_ABSTRACT1] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_ABSTRACT_RANGE]) THEN
  TRY AP_TERM_TAC THEN ASM_ARITH_TAC);;
let source_abstract_range_theorems=[
 "SOURCE_ABSTRACT_RANGE_ZERO",SOURCE_ABSTRACT_RANGE_ZERO;
 "SOURCE_ABSTRACT_RANGE_SINGLE",SOURCE_ABSTRACT_RANGE_SINGLE;
 "SOURCE_ABSTRACT_RANGE_SUCCESSOR",SOURCE_ABSTRACT_RANGE_SUCCESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ABSTRACT RANGE VERIFIED] %s\n%!" name)source_abstract_range_theorems;;
