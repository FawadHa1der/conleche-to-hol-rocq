(* The pinned source's annotated free-variable shift. An annotation is shifted
   exactly when its enclosing free variable is shifted; it is not an ordinary
   unannotated renaming. These structural laws do not assume checker soundness. *)
open Con_leche;;
open Source_syntax;;
let SOURCE_DEPTH_SHIFT = new_recursive_definition expr_RECURSION
 `(!p i. source_depthShift p(EBVar i)=EBVar i) /\
  (!p i ty. source_depthShift p(EFVar i ty)=if p<=i then EFVar(SUC i)(source_depthShift p ty) else EFVar i ty) /\
  (!p u. source_depthShift p(ESort u)=ESort u) /\
  (!p n us. source_depthShift p(EConst n us)=EConst n us) /\
  (!p f a. source_depthShift p(EApp f a)=EApp(source_depthShift p f)(source_depthShift p a)) /\
  (!p a b. source_depthShift p(ELam a b)=ELam(source_depthShift p a)(source_depthShift p b)) /\
  (!p a b. source_depthShift p(EForall a b)=EForall(source_depthShift p a)(source_depthShift p b)) /\
  (!p a b c. source_depthShift p(ELet a b c)=ELet(source_depthShift p a)(source_depthShift p b)(source_depthShift p c)) /\
  (!p l. source_depthShift p(ELit l)=ELit l) /\
  (!p n i e. source_depthShift p(EProj n i e)=EProj n i(source_depthShift p e))`;;
let SOURCE_DEPTH_UNSHIFT = new_recursive_definition expr_RECURSION
 `(!p i. source_depthUnshift p(EBVar i)=EBVar i) /\
  (!p i ty. source_depthUnshift p(EFVar i ty)=if p<i then EFVar(PRE i)(source_depthUnshift p ty) else EFVar i ty) /\
  (!p u. source_depthUnshift p(ESort u)=ESort u) /\
  (!p n us. source_depthUnshift p(EConst n us)=EConst n us) /\
  (!p f a. source_depthUnshift p(EApp f a)=EApp(source_depthUnshift p f)(source_depthUnshift p a)) /\
  (!p a b. source_depthUnshift p(ELam a b)=ELam(source_depthUnshift p a)(source_depthUnshift p b)) /\
  (!p a b. source_depthUnshift p(EForall a b)=EForall(source_depthUnshift p a)(source_depthUnshift p b)) /\
  (!p a b c. source_depthUnshift p(ELet a b c)=ELet(source_depthUnshift p a)(source_depthUnshift p b)(source_depthUnshift p c)) /\
  (!p l. source_depthUnshift p(ELit l)=ELit l) /\
  (!p n i e. source_depthUnshift p(EProj n i e)=EProj n i(source_depthUnshift p e))`;;
let source_depth_shift_arithmetic = prove
 (`(!p i. p<=i ==> p<SUC i) /\ (!p i. ~(p<=i) ==> ~(p<i)) /\
   (!i p. SUC i<=p ==> ~(p<=i)) /\
   (!p i d. ~(p<=i) /\ p<=d ==> i<d) /\
   (!p i d. ~(p<=i) /\ p<=d ==> i<SUC d) /\
   (!p d i. p<=d /\ ~(p<=i) ==> ~(i=SUC d))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NOT_LE;LT_SUC_LE;LE_SUC_LT] THEN
  MESON_TAC[LT_IMP_LE;LTE_TRANS;LET_TRANS;LE_TRANS;LT_REFL;LT]);;
let SOURCE_DEPTH_SHIFT_INVERSE = prove
 (`!e p. source_depthUnshift p(source_depthShift p e)=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_DEPTH_UNSHIFT] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_UNSHIFT;PRE;
   source_depth_shift_arithmetic;source_depth_shift_arithmetic]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_INJECTIVE = prove
 (`!p a b. source_depthShift p a=source_depthShift p b <=> a=b`,
  MESON_TAC[SOURCE_DEPTH_SHIFT_INVERSE]);;
let SOURCE_DEPTH_SHIFT_BOUND = prove
 (`!e p. source_bvarBound(source_depthShift p e)=source_bvarBound e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_BVARBOUND] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_SELF = prove
 (`!e p. source_fvarRange e<=p ==> source_depthShift p e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_FVARRANGE;UC_MAX_LE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[source_depth_shift_arithmetic]);;
let SOURCE_DEPTH_SHIFT_SCOPED = prove
 (`!e p d. p<=d ==> (source_wscoped(SUC d)(source_depthShift p e) <=> source_wscoped d e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_WSCOPED] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_WSCOPED;LT_SUC;
   source_depth_shift_arithmetic;source_depth_shift_arithmetic]) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[source_depth_shift_arithmetic]);;
let SOURCE_DEPTH_SHIFT_INST = prove
 (`!e p v k. source_depthShift p(source_inst1 v k e)=source_inst1(source_depthShift p v)k(source_depthShift p e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INST1] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INST1]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_ABSTRACT = prove
 (`!e p d k. p<=d ==> source_depthShift p(source_abstract1 d k e)=source_abstract1(SUC d)k(source_depthShift p e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_ABSTRACT1] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_ABSTRACT1]) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[SUC_INJ;source_depth_shift_arithmetic]);;
let SOURCE_DEPTH_SHIFT_HEAD = prove
 (`!e p. getAppFn(source_depthShift p e)=source_depthShift p(getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;getAppFn] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[getAppFn]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_ARGS = prove
 (`!e p. getAppArgs(source_depthShift p e)=MAP(source_depthShift p)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;getAppArgs;MAP;MAP_APPEND] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[getAppArgs]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_APPS = prove
 (`!xs p f. source_depthShift p(mkAppN f xs)=mkAppN(source_depthShift p f)(MAP(source_depthShift p)xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;MAP;SOURCE_DEPTH_SHIFT]);;
let source_depth_shift_theorems = [
 "SOURCE_DEPTH_SHIFT_INVERSE",SOURCE_DEPTH_SHIFT_INVERSE;
 "SOURCE_DEPTH_SHIFT_INJECTIVE",SOURCE_DEPTH_SHIFT_INJECTIVE;
 "SOURCE_DEPTH_SHIFT_BOUND",SOURCE_DEPTH_SHIFT_BOUND;
 "SOURCE_DEPTH_SHIFT_SELF",SOURCE_DEPTH_SHIFT_SELF;
 "SOURCE_DEPTH_SHIFT_SCOPED",SOURCE_DEPTH_SHIFT_SCOPED;
 "SOURCE_DEPTH_SHIFT_INST",SOURCE_DEPTH_SHIFT_INST;
 "SOURCE_DEPTH_SHIFT_ABSTRACT",SOURCE_DEPTH_SHIFT_ABSTRACT;
 "SOURCE_DEPTH_SHIFT_HEAD",SOURCE_DEPTH_SHIFT_HEAD;
 "SOURCE_DEPTH_SHIFT_ARGS",SOURCE_DEPTH_SHIFT_ARGS;
 "SOURCE_DEPTH_SHIFT_APPS",SOURCE_DEPTH_SHIFT_APPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE DEPTH SHIFT VERIFIED] %s\n%!" name)source_depth_shift_theorems;;
