(* Syntactic occurrence, opening, and hole-replacement machinery for positivity. *)
open Con_leche;;
open Source_syntax;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_records;;
let SOURCE_OPTION_BIND = new_recursive_definition option_RECURSION
 `(!f:A->B option. source_optionBind NONE f=NONE) /\
  (!x:A. !f:A->B option. source_optionBind(SOME x)f=f x)`;;
let SOURCE_FILTER_MAP = new_recursive_definition list_RECURSION
 `(!f:A->B option. source_filterMap f []=[]) /\
  (!x:A. !xs:A list. !f:A->B option. source_filterMap f(CONS x xs)=match f x with
   NONE -> source_filterMap f xs | SOME y -> CONS y(source_filterMap f xs))`;;
let SOURCE_OPTION_MAP_M = new_recursive_definition list_RECURSION
 `(!f:A->B option. source_optionMapM f []=SOME []) /\
  (!x:A. !xs:A list. !f:A->B option. source_optionMapM f(CONS x xs)=
   source_optionBind(f x)(\y. source_optionMap(CONS y)(source_optionMapM f xs)))`;;
let SOURCE_NEST_OCC = new_recursive_definition expr_RECURSION
 `(!names lo hi i. source_nestOcc names lo hi(EBVar i) <=> F) /\
  (!names lo hi i ty. source_nestOcc names lo hi(EFVar i ty) <=> lo<=i /\ i<hi) /\
  (!names lo hi u. source_nestOcc names lo hi(ESort u) <=> F) /\
  (!names lo hi c us. source_nestOcc names lo hi(EConst c us) <=> MEM c names) /\
  (!names lo hi a b. source_nestOcc names lo hi(EApp a b) <=> source_nestOcc names lo hi a \/ source_nestOcc names lo hi b) /\
  (!names lo hi a b. source_nestOcc names lo hi(ELam a b) <=> source_nestOcc names lo hi a \/ source_nestOcc names lo hi b) /\
  (!names lo hi a b. source_nestOcc names lo hi(EForall a b) <=> source_nestOcc names lo hi a \/ source_nestOcc names lo hi b) /\
  (!names lo hi a b c. source_nestOcc names lo hi(ELet a b c) <=> source_nestOcc names lo hi a \/ source_nestOcc names lo hi b \/ source_nestOcc names lo hi c) /\
  (!names lo hi l. source_nestOcc names lo hi(ELit l) <=> F) /\
  (!names lo hi sn i e. source_nestOcc names lo hi(EProj sn i e) <=> source_nestOcc names lo hi e)`;;
let SOURCE_INST_PIS_WITH = new_recursive_definition list_RECURSION
 `(!e. source_instPisWith [] e=SOME e) /\
  (!a args e. source_instPisWith(CONS a args)e=match e with
   EForall dom body -> source_instPisWith args(source_inst1 a 0 body) | _ -> NONE)`;;
let SOURCE_EXPR_DEPTH = new_recursive_definition expr_RECURSION
 `(!i. source_exprDepth(EBVar i)=1) /\ (!i ty. source_exprDepth(EFVar i ty)=1) /\
  (!u. source_exprDepth(ESort u)=1) /\ (!c us. source_exprDepth(EConst c us)=1) /\
  (!a b. source_exprDepth(EApp a b)=SUC(MAX(source_exprDepth a)(source_exprDepth b))) /\
  (!a b. source_exprDepth(ELam a b)=SUC(MAX(source_exprDepth a)(source_exprDepth b))) /\
  (!a b. source_exprDepth(EForall a b)=SUC(MAX(source_exprDepth a)(source_exprDepth b))) /\
  (!a b c. source_exprDepth(ELet a b c)=SUC(MAX(MAX(source_exprDepth a)(source_exprDepth b))(source_exprDepth c))) /\
  (!l. source_exprDepth(ELit l)=1) /\ (!sn i e. source_exprDepth(EProj sn i e)=SUC(source_exprDepth e))`;;
let SOURCE_WHNF_WALK_FUEL = new_definition `source_whnfWalkFuel e=source_exprDepth e+1024`;;
let SOURCE_HAS_LOOSE_BVAR = new_recursive_definition expr_RECURSION
 `(!i j. source_hasLooseBVar i(EBVar j) <=> i=j) /\
  (!i j ty. source_hasLooseBVar i(EFVar j ty) <=> F) /\
  (!i u. source_hasLooseBVar i(ESort u) <=> F) /\ (!i c us. source_hasLooseBVar i(EConst c us) <=> F) /\
  (!i a b. source_hasLooseBVar i(EApp a b) <=> source_hasLooseBVar i a \/ source_hasLooseBVar i b) /\
  (!i a b. source_hasLooseBVar i(ELam a b) <=> source_hasLooseBVar i a \/ source_hasLooseBVar(SUC i)b) /\
  (!i a b. source_hasLooseBVar i(EForall a b) <=> source_hasLooseBVar i a \/ source_hasLooseBVar(SUC i)b) /\
  (!i a b c. source_hasLooseBVar i(ELet a b c) <=> source_hasLooseBVar i a \/ source_hasLooseBVar i b \/ source_hasLooseBVar(SUC i)c) /\
  (!i l. source_hasLooseBVar i(ELit l) <=> F) /\
  (!i sn j e. source_hasLooseBVar i(EProj sn j e) <=> source_hasLooseBVar i e)`;;
let SOURCE_STRUCT_USED_LATER = new_definition
 `source_structUsedLater cty np j <=> match source_stripPis(np+j+1)cty with
   SOME(ds,rest) -> source_hasLooseBVar 0 rest | NONE -> F`;;
let SOURCE_REPLACE_FVARS = new_recursive_definition expr_RECURSION
 `(!f i. source_replaceFVars f(EBVar i)=EBVar i) /\
  (!f i ty. source_replaceFVars f(EFVar i ty)=match f i with SOME x -> x | NONE -> EFVar i ty) /\
  (!f u. source_replaceFVars f(ESort u)=ESort u) /\ (!f c us. source_replaceFVars f(EConst c us)=EConst c us) /\
  (!f a b. source_replaceFVars f(EApp a b)=EApp(source_replaceFVars f a)(source_replaceFVars f b)) /\
  (!f a b. source_replaceFVars f(ELam a b)=ELam(source_replaceFVars f a)(source_replaceFVars f b)) /\
  (!f a b. source_replaceFVars f(EForall a b)=EForall(source_replaceFVars f a)(source_replaceFVars f b)) /\
  (!f a b c. source_replaceFVars f(ELet a b c)=ELet(source_replaceFVars f a)(source_replaceFVars f b)(source_replaceFVars f c)) /\
  (!f l. source_replaceFVars f(ELit l)=ELit l) /\
  (!f sn i e. source_replaceFVars f(EProj sn i e)=EProj sn i(source_replaceFVars f e))`;;
let SOURCE_PH_APP = new_recursive_definition num_RECURSION
 `(!b e. source_phApp b e 0=match e with EConst c us -> SOME(c,us) | _ -> NONE) /\
  (!n b e. source_phApp b e(SUC n)=match e with
   EApp f(EFVar j ty) -> if j=b+n then source_phApp b f n else NONE | _ -> NONE)`;;
let SOURCE_APP_HOLE = new_definition
 `source_appHole(f:kname->klevel list->kexpr option)b n e=source_optionBind(source_phApp b e n)(\q. f(FST q)(SND q))`;;
let SOURCE_REPLACE_APPS = new_recursive_definition expr_RECURSION
 `(!f b n i. source_replaceApps f b n(EBVar i)=EBVar i) /\
  (!f b n i ty. source_replaceApps f b n(EFVar i ty)=EFVar i ty) /\
  (!f b n u. source_replaceApps f b n(ESort u)=ESort u) /\
  (!f b n c us. source_replaceApps f b n(EConst c us)=match source_appHole f b n(EConst c us) with SOME h -> h | NONE -> EConst c us) /\
  (!f b n a x. source_replaceApps f b n(EApp a x)=match source_appHole f b n(EApp a x) with
   SOME h -> h | NONE -> EApp(source_replaceApps f b n a)(source_replaceApps f b n x)) /\
  (!f b n a x. source_replaceApps f b n(ELam a x)=ELam(source_replaceApps f b n a)(source_replaceApps f b n x)) /\
  (!f b n a x. source_replaceApps f b n(EForall a x)=EForall(source_replaceApps f b n a)(source_replaceApps f b n x)) /\
  (!f b n a x body. source_replaceApps f b n(ELet a x body)=ELet(source_replaceApps f b n a)(source_replaceApps f b n x)(source_replaceApps f b n body)) /\
  (!f b n l. source_replaceApps f b n(ELit l)=ELit l) /\
  (!f b n sn i e. source_replaceApps f b n(EProj sn i e)=EProj sn i(source_replaceApps f b n e))`;;
let SOURCE_OPTION_BIND_SOME = prove
 (`!opt:A option. !f:A->B option. !b. source_optionBind opt f=SOME b <=> ?a. opt=SOME a /\ f a=SOME b`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:A option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_BIND;distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_NEST_OCC_EMPTY = prove
 (`!e. ~source_nestOcc [] 0 0 e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_NEST_OCC;MEM;LT] THEN MESON_TAC[]);;
let SOURCE_INST_PIS_APPEND = prove
 (`!args rest e. source_instPisWith(APPEND args rest)e=
   source_optionBind(source_instPisWith args e)(source_instPisWith rest)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;SOURCE_INST_PIS_WITH;SOURCE_OPTION_BIND] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_INST_PIS_WITH;SOURCE_OPTION_BIND]);;
let SOURCE_REPLACE_FVARS_NONE = prove
 (`!e. source_replaceFVars(\i. NONE)e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_REPLACE_FVARS] THEN MESON_TAC[]);;
let SOURCE_FILTER_MAP_MEMBER = prove
 (`!xs:A list. !f:A->B option. !b. MEM b(source_filterMap f xs) <=> ?a. MEM a xs /\ f a=SOME b`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_FILTER_MAP;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FILTER_MAP;MEM] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:B` ASSUME_TAC)
   (ISPEC `(f:A->B option)h`(cases "option")) THEN
  ASM_REWRITE_TAC[MEM;distinctness "option";injectivity "option"] THEN ASM_MESON_TAC[distinctness "option";injectivity "option"]);;
let source_nest_syntax_theorems = [
 "SOURCE_OPTION_BIND_SOME",SOURCE_OPTION_BIND_SOME;
 "SOURCE_NEST_OCC_EMPTY",SOURCE_NEST_OCC_EMPTY;
 "SOURCE_INST_PIS_APPEND",SOURCE_INST_PIS_APPEND;
 "SOURCE_REPLACE_FVARS_NONE",SOURCE_REPLACE_FVARS_NONE;
 "SOURCE_FILTER_MAP_MEMBER",SOURCE_FILTER_MAP_MEMBER];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NEST SYNTAX VERIFIED] %s\n%!" name)source_nest_syntax_theorems;;
