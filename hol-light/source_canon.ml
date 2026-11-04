(* Pinned Kernel/Canon.lean. The comparison walks both source expressions
   together; its theorem relates it to the independently rebuilt canonical form. *)
open Con_leche;;
let SOURCE_CANON_LEVEL = new_recursive_definition level_RECURSION
 `(!m. source_canonLevel m LZero=LZero) /\
  (!m u. source_canonLevel m (LSucc u)=LSucc(source_canonLevel m u)) /\
  (!m u v. source_canonLevel m (LMax u v)=LMax(source_canonLevel m u)(source_canonLevel m v)) /\
  (!m u v. source_canonLevel m (LIMax u v)=LIMax(source_canonLevel m u)(source_canonLevel m v)) /\
  (!m n. source_canonLevel m (LParam n)=LParam(m n))`;;
let SOURCE_CANON_EXPR = new_recursive_definition expr_RECURSION
 `(!m i. source_canonExpr m (EBVar i)=EBVar i) /\
  (!m i ty. source_canonExpr m (EFVar i ty)=EFVar i(source_canonExpr m ty)) /\
  (!m u. source_canonExpr m (ESort u)=ESort(source_canonLevel m u)) /\
  (!m n us. source_canonExpr m (EConst n us)=EConst n(MAP(source_canonLevel m)us)) /\
  (!m f a. source_canonExpr m (EApp f a)=EApp(source_canonExpr m f)(source_canonExpr m a)) /\
  (!m ty b. source_canonExpr m (ELam ty b)=ELam(source_canonExpr m ty)(source_canonExpr m b)) /\
  (!m ty b. source_canonExpr m (EForall ty b)=EForall(source_canonExpr m ty)(source_canonExpr m b)) /\
  (!m ty v b. source_canonExpr m (ELet ty v b)=ELet(source_canonExpr m ty)(source_canonExpr m v)(source_canonExpr m b)) /\
  (!m l. source_canonExpr m (ELit l)=ELit l) /\
  (!m s i e. source_canonExpr m (EProj s i e)=EProj s i(source_canonExpr m e))`;;
let SOURCE_FIND_INDEX = new_recursive_definition list_RECURSION
 `(!n. source_findIndex n []=NONE) /\
  (!n p ps. source_findIndex n (CONS p ps)=if p=n then SOME 0 else
    match source_findIndex n ps with NONE -> NONE | SOME i -> SOME(SUC i))`;;
let SOURCE_CANON_NAME_MAP = new_definition
 `source_canonNameMap ps n=match source_findIndex n ps with NONE -> n | SOME i -> NNum NAnon i`;;
let SOURCE_NUMBERED_FROM = new_recursive_definition num_RECURSION
 `(!start. source_numberedFrom 0 start=[]) /\
  (!n start. source_numberedFrom (SUC n) start=CONS(NNum NAnon start)(source_numberedFrom n (SUC start)))`;;
let SOURCE_CANON_VAL = new_definition
 `source_canonVal cv=MK_constant_val (cv_name cv) (source_numberedFrom (LENGTH(cv_lparams cv)) 0)
    (source_canonExpr (source_canonNameMap(cv_lparams cv)) (cv_type cv))`;;
let SOURCE_CANON_EXPR_FAST = new_recursive_definition expr_RECURSION
 `(!m m' i b. source_canonExprFast m m' (EBVar i) b <=> match b with EBVar j -> i=j | _ -> F) /\
  (!m m' i ty b. source_canonExprFast m m' (EFVar i ty) b <=> match b with EFVar j ty' -> i=j /\ source_canonExprFast m m' ty ty' | _ -> F) /\
  (!m m' u b. source_canonExprFast m m' (ESort u) b <=> match b with ESort v -> source_canonLevel m u=source_canonLevel m' v | _ -> F) /\
  (!m m' n us b. source_canonExprFast m m' (EConst n us) b <=> match b with EConst n' vs -> n=n' /\ MAP(source_canonLevel m)us=MAP(source_canonLevel m')vs | _ -> F) /\
  (!m m' f a b. source_canonExprFast m m' (EApp f a) b <=> match b with EApp f' a' -> source_canonExprFast m m' f f' /\ source_canonExprFast m m' a a' | _ -> F) /\
  (!m m' ty body b. source_canonExprFast m m' (ELam ty body) b <=> match b with ELam ty' body' -> source_canonExprFast m m' ty ty' /\ source_canonExprFast m m' body body' | _ -> F) /\
  (!m m' ty body b. source_canonExprFast m m' (EForall ty body) b <=> match b with EForall ty' body' -> source_canonExprFast m m' ty ty' /\ source_canonExprFast m m' body body' | _ -> F) /\
  (!m m' ty v body b. source_canonExprFast m m' (ELet ty v body) b <=> match b with ELet ty' v' body' -> source_canonExprFast m m' ty ty' /\ source_canonExprFast m m' v v' /\ source_canonExprFast m m' body body' | _ -> F) /\
  (!m m' l b. source_canonExprFast m m' (ELit l) b <=> match b with ELit l' -> l=l' | _ -> F) /\
  (!m m' s i e b. source_canonExprFast m m' (EProj s i e) b <=> match b with EProj s' i' e' -> s=s' /\ i=i' /\ source_canonExprFast m m' e e' | _ -> F)`;;
let SOURCE_CANON_VAL_FAST = new_definition
 `source_canonValFast a b <=> cv_name a=cv_name b /\ LENGTH(cv_lparams a)=LENGTH(cv_lparams b) /\
   source_canonExprFast (source_canonNameMap(cv_lparams a)) (source_canonNameMap(cv_lparams b)) (cv_type a) (cv_type b)`;;
let SOURCE_CANON_EXPR_FAST_EXACT = prove
 (`!a b m m'. source_canonExprFast m m' a b <=> source_canonExpr m a=source_canonExpr m' b`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr` (cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CANON_EXPR_FAST; SOURCE_CANON_EXPR; injectivity "kexpr"; distinctness "kexpr"]);;
let SOURCE_NUMBERED_LENGTH = prove
 (`!n start. LENGTH(source_numberedFrom n start)=n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_NUMBERED_FROM; LENGTH]);;
let SOURCE_NUMBERED_EQUAL = prove
 (`!n m. source_numberedFrom n 0=source_numberedFrom m 0 <=> n=m`,
  MESON_TAC[SOURCE_NUMBERED_LENGTH]);;
let SOURCE_CANON_VAL_FAST_EXACT = prove
 (`!a b. source_canonValFast a b <=> source_canonVal a=source_canonVal b`,
  REWRITE_TAC[SOURCE_CANON_VAL_FAST; SOURCE_CANON_VAL; SOURCE_CANON_EXPR_FAST_EXACT;
    injectivity "constant_val"; SOURCE_NUMBERED_EQUAL]);;
let source_canon_theorems = [
 "SOURCE_CANON_EXPR_FAST_EXACT",SOURCE_CANON_EXPR_FAST_EXACT;
 "SOURCE_NUMBERED_LENGTH",SOURCE_NUMBERED_LENGTH;
 "SOURCE_NUMBERED_EQUAL",SOURCE_NUMBERED_EQUAL;
 "SOURCE_CANON_VAL_FAST_EXACT",SOURCE_CANON_VAL_FAST_EXACT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE CANON VERIFIED] %s\n%!" name) source_canon_theorems;;
