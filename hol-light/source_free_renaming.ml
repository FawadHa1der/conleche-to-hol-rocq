(* Annotation-erased free-variable renaming. This transports the actual
   classification opening to the indices of generated rule variables. *)
open Con_leche;;
open Source_canonical_erasure;;
let SOURCE_RENAME_FREE = new_definition
 `source_renameFree (f:num->num) e=source_replaceFVars(\i. SOME(EFVar(f i)(ESort LZero)))e`;;
let SOURCE_RENAME_FREE_CLAUSES = prove
 (`(!f i. source_renameFree f(EBVar i)=EBVar i) /\
   (!f i ty. source_renameFree f(EFVar i ty)=EFVar(f i)(ESort LZero)) /\
   (!f u. source_renameFree f(ESort u)=ESort u) /\
   (!f n us. source_renameFree f(EConst n us)=EConst n us) /\
   (!f a b. source_renameFree f(EApp a b)=EApp(source_renameFree f a)(source_renameFree f b)) /\
   (!f a b. source_renameFree f(ELam a b)=ELam(source_renameFree f a)(source_renameFree f b)) /\
   (!f a b. source_renameFree f(EForall a b)=EForall(source_renameFree f a)(source_renameFree f b)) /\
   (!f a b c. source_renameFree f(ELet a b c)=ELet(source_renameFree f a)(source_renameFree f b)(source_renameFree f c)) /\
   (!f l. source_renameFree f(ELit l)=ELit l) /\
   (!f n i e. source_renameFree f(EProj n i e)=EProj n i(source_renameFree f e))`,
  REWRITE_TAC[SOURCE_RENAME_FREE;SOURCE_REPLACE_FVARS]);;
let SOURCE_RENAME_FREE_INST = prove
 (`!e f a k. source_renameFree f(source_inst1 a k e)=
   source_inst1(source_renameFree f a)k(source_renameFree f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_RENAME_FREE_CLAUSES;SOURCE_INST1] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_RENAME_FREE_CLAUSES]) THEN MESON_TAC[]);;
let SOURCE_RENAME_FREE_ERASE = prove
 (`!e f. source_renameFree f(source_eraseFVarTys e)=source_renameFree f e /\
   source_eraseFVarTys(source_renameFree f e)=source_renameFree f e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_RENAME_FREE_CLAUSES;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[]);;
let SOURCE_RENAME_FREE_BELOW = prove
 (`!e f d. (!i. i<d ==> f i=i) /\ source_fvarRange e<=d ==>
   source_renameFree f e=source_eraseFVarTys e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_RENAME_FREE_CLAUSES;SOURCE_ERASE_FVAR_TYS;
    SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE;UC_MAX_LE;LE_SUC_LT] THEN MESON_TAC[]);;
let SOURCE_RENAME_FREE_APP = prove
 (`!xs f e. source_renameFree f(mkAppN e xs)=mkAppN(source_renameFree f e)(MAP(source_renameFree f)xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;MAP;SOURCE_RENAME_FREE_CLAUSES]);;
let source_free_renaming_theorems=[
 "SOURCE_RENAME_FREE_CLAUSES",SOURCE_RENAME_FREE_CLAUSES;
 "SOURCE_RENAME_FREE_INST",SOURCE_RENAME_FREE_INST;
 "SOURCE_RENAME_FREE_ERASE",SOURCE_RENAME_FREE_ERASE;
 "SOURCE_RENAME_FREE_BELOW",SOURCE_RENAME_FREE_BELOW;
 "SOURCE_RENAME_FREE_APP",SOURCE_RENAME_FREE_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FREE RENAMING VERIFIED] %s\n%!" name)source_free_renaming_theorems;;
