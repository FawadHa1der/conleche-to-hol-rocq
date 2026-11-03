(* Exact source bulk substitution. The prefix recursion is bounded by the
   replacement count, and stability proves that this adds no cutoff. *)
open Con_leche;;
let SOURCE_TAKE = new_recursive_definition list_RECURSION
 `(!n. source_take n [] = []) /\
  (!n h t. source_take n (CONS h t) = if n = 0 then [] else CONS h (source_take (n-1) t))`;;
let SOURCE_NTH = new_recursive_definition list_RECURSION
 `(!n. source_nth n [] = EBVar 0) /\
  (!n h t. source_nth n (CONS h t) = if n = 0 then h else source_nth (n-1) t)`;;
let SOURCE_INST_WALK = new_recursive_definition expr_RECURSION
 `(!replace count i d. source_instWalk replace count (EBVar i) d =
    if i < d then EBVar i else if i-d < count then replace (i-d) d else EBVar (i-count)) /\
  (!replace count i ty d. source_instWalk replace count (EFVar i ty) d = EFVar i ty) /\
  (!replace count u d. source_instWalk replace count (ESort u) d = ESort u) /\
  (!replace count c us d. source_instWalk replace count (EConst c us) d = EConst c us) /\
  (!replace count f a d. source_instWalk replace count (EApp f a) d = EApp (source_instWalk replace count f d) (source_instWalk replace count a d)) /\
  (!replace count A b d. source_instWalk replace count (ELam A b) d = ELam (source_instWalk replace count A d) (source_instWalk replace count b (SUC d))) /\
  (!replace count A B d. source_instWalk replace count (EForall A B) d = EForall (source_instWalk replace count A d) (source_instWalk replace count B (SUC d))) /\
  (!replace count ty v b d. source_instWalk replace count (ELet ty v b) d = ELet (source_instWalk replace count ty d) (source_instWalk replace count v d) (source_instWalk replace count b (SUC d))) /\
  (!replace count l d. source_instWalk replace count (ELit l) d = ELit l) /\
  (!replace count sn i e d. source_instWalk replace count (EProj sn i e) d = EProj sn i (source_instWalk replace count e d))`;;
let SOURCE_INST_BOUNDED = new_recursive_definition num_RECURSION
 `(!vs e d. source_instBounded 0 vs e d = e) /\
  (!fuel vs e d. source_instBounded (SUC fuel) vs e d =
    source_instWalk (\k depth. source_instBounded fuel (source_take k vs) (source_nth k vs) depth) (LENGTH vs) e d)`;;
let SOURCE_INSTANTIATE_LIST = new_definition
 `source_instantiateList vs e d = source_instBounded (LENGTH vs) vs e d`;;
let SOURCE_TAKE_ZERO = prove
 (`!xs:A list. source_take 0 xs = []`, LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TAKE]);;
let SOURCE_TAKE_LE = prove
 (`!xs:A list. !n. LENGTH (source_take n xs) <= n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TAKE; LENGTH; LE_0] THEN GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[SOURCE_TAKE_ZERO; NOT_SUC; SUC_SUB1; LENGTH; LE_SUC; LE_0]);;
let SOURCE_INST_WALK_ZERO = prove
 (`!e replace d. source_instWalk replace 0 e d = e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST_WALK; LT; SUB_0] THEN MESON_TAC[]);;
let SOURCE_INST_BOUND_NIL = prove
 (`!fuel e d. source_instBounded fuel [] e d = e`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_INST_BOUNDED; LENGTH; SOURCE_INST_WALK_ZERO]);;
let SOURCE_INST_WALK_EXT = prove
 (`!e f g count d. (!k depth. k < count ==> f k depth = g k depth) ==>
    source_instWalk f count e d = source_instWalk g count e d`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST_WALK] THEN REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE LIST INST] SOURCE_INST_BOUND_STABLE\n%!";;
let SOURCE_INST_BOUND_STABLE = prove
 (`!fuel other vs e d. LENGTH vs <= fuel /\ LENGTH vs <= other ==>
    source_instBounded fuel vs e d = source_instBounded other vs e d`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1 LE; LENGTH_EQ_NIL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INST_BOUND_NIL];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `other:num` num_CASES) THENL
     [REWRITE_TAC[CONJUNCT1 LE; LENGTH_EQ_NIL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INST_BOUND_NIL];
      STRIP_TAC THEN REWRITE_TAC[SOURCE_INST_BOUNDED] THEN MATCH_MP_TAC SOURCE_INST_WALK_EXT THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[SOURCE_TAKE_LE; LTE_TRANS; LT_SUC_LE; LE_TRANS]]]);;
let () = Printf.printf "[SOURCE LIST INST] SOURCE_INSTANTIATE_LIST_EQUATION\n%!";;
let SOURCE_INSTANTIATE_LIST_EQUATION = prove
 (`!vs e d. source_instantiateList vs e d =
    source_instWalk (\k depth. source_instantiateList (source_take k vs) (source_nth k vs) depth) (LENGTH vs) e d`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INSTANTIATE_LIST; LENGTH; SOURCE_INST_BOUND_NIL; SOURCE_INST_WALK_ZERO];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INSTANTIATE_LIST; LENGTH; SOURCE_INST_BOUNDED] THEN
    MATCH_MP_TAC SOURCE_INST_WALK_EXT THEN REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SOURCE_INST_BOUND_STABLE THEN REWRITE_TAC[LE_REFL] THEN
    ASM_MESON_TAC[SOURCE_TAKE_LE; LE_TRANS; LT_SUC_LE]]);;
let SOURCE_INSTANTIATE_LIST_NIL = prove
 (`!e d. source_instantiateList [] e d = e`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST; LENGTH; SOURCE_INST_BOUND_NIL]);;
let SOURCE_INSTANTIATE_LIST_BVAR = prove
 (`!vs i d. source_instantiateList vs (EBVar i) d =
    if i < d then EBVar i else if i-d < LENGTH vs then
      source_instantiateList (source_take (i-d) vs) (source_nth (i-d) vs) d else EBVar (i-LENGTH vs)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_FVAR = prove
 (`!vs i ty d. source_instantiateList vs (EFVar i ty) d = EFVar i ty`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_APP = prove
 (`!vs f a d. source_instantiateList vs (EApp f a) d =
    EApp (source_instantiateList vs f d) (source_instantiateList vs a d)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_LAM = prove
 (`!vs A b d. source_instantiateList vs (ELam A b) d =
    ELam (source_instantiateList vs A d) (source_instantiateList vs b (SUC d))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_SORT = prove
 (`!vs u d. source_instantiateList vs (ESort u) d = ESort u`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_CONST = prove
 (`!vs c us d. source_instantiateList vs (EConst c us) d = EConst c us`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_PI = prove
 (`!vs A B d. source_instantiateList vs (EForall A B) d = EForall (source_instantiateList vs A d) (source_instantiateList vs B (SUC d))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_LET = prove
 (`!vs ty v b d. source_instantiateList vs (ELet ty v b) d = ELet (source_instantiateList vs ty d) (source_instantiateList vs v d) (source_instantiateList vs b (SUC d))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_LIT = prove
 (`!vs l d. source_instantiateList vs (ELit l) d = ELit l`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_INSTANTIATE_LIST_PROJ = prove
 (`!vs sn i e d. source_instantiateList vs (EProj sn i e) d = EProj sn i (source_instantiateList vs e d)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_EQUATION] THEN REWRITE_TAC[SOURCE_INST_WALK]);;
let SOURCE_EARLIER_REPLACEMENT_REVISITED = prove
 (`!c. source_instantiateList [EConst c []; EBVar 0] (EBVar 1) 0 = EConst c []`,
  GEN_TAC THEN REPEAT(CHANGED_TAC
    (REWRITE_TAC[SOURCE_INSTANTIATE_LIST_BVAR; SOURCE_INSTANTIATE_LIST_CONST;
      SOURCE_TAKE; SOURCE_NTH; LENGTH; GSYM ONE; ARITH_EQ; ARITH_LT; ARITH_SUB] THEN CONV_TAC NUM_REDUCE_CONV)));;
let source_list_inst_theorems = [
  "SOURCE_INSTANTIATE_LIST_SORT",SOURCE_INSTANTIATE_LIST_SORT;
  "SOURCE_INSTANTIATE_LIST_CONST",SOURCE_INSTANTIATE_LIST_CONST;
  "SOURCE_INSTANTIATE_LIST_PI",SOURCE_INSTANTIATE_LIST_PI;
  "SOURCE_INSTANTIATE_LIST_LET",SOURCE_INSTANTIATE_LIST_LET;
  "SOURCE_INSTANTIATE_LIST_LIT",SOURCE_INSTANTIATE_LIST_LIT;
  "SOURCE_INSTANTIATE_LIST_PROJ",SOURCE_INSTANTIATE_LIST_PROJ;
  "SOURCE_EARLIER_REPLACEMENT_REVISITED",SOURCE_EARLIER_REPLACEMENT_REVISITED;
  "SOURCE_TAKE_ZERO",SOURCE_TAKE_ZERO;
  "SOURCE_TAKE_LE",SOURCE_TAKE_LE;
  "SOURCE_INST_WALK_ZERO",SOURCE_INST_WALK_ZERO;
  "SOURCE_INST_BOUND_NIL",SOURCE_INST_BOUND_NIL;
  "SOURCE_INST_WALK_EXT",SOURCE_INST_WALK_EXT;
  "SOURCE_INST_BOUND_STABLE",SOURCE_INST_BOUND_STABLE;
  "SOURCE_INSTANTIATE_LIST_EQUATION",SOURCE_INSTANTIATE_LIST_EQUATION;
  "SOURCE_INSTANTIATE_LIST_NIL",SOURCE_INSTANTIATE_LIST_NIL;
  "SOURCE_INSTANTIATE_LIST_BVAR",SOURCE_INSTANTIATE_LIST_BVAR;
  "SOURCE_INSTANTIATE_LIST_FVAR",SOURCE_INSTANTIATE_LIST_FVAR;
  "SOURCE_INSTANTIATE_LIST_APP",SOURCE_INSTANTIATE_LIST_APP;
  "SOURCE_INSTANTIATE_LIST_LAM",SOURCE_INSTANTIATE_LIST_LAM;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE LIST INST VERIFIED] %s\n%!" name) source_list_inst_theorems;;
