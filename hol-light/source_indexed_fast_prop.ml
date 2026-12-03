(* The fast proposition reader instantiated at actual FEnv lookups.
   Its projection arm reads the whole table and accepts only negative
   evidence, exactly as PropRead.headProofPW. *)
open Con_leche;;
open Level_zeroness;;
open Source_inference;;
open Source_prop_read;;
open Source_nest_syntax;;
open Source_table_records;;
open Source_indexed_env;;
open Source_refinement_inference;;
let SOURCE_INDEXED_UNWRAP_ID_DEFS = new_recursive_definition num_RECURSION
 `(!fe e. source_indexedUnwrapIdDefs fe 0 e = e) /\
  (!fuel fe e. source_indexedUnwrapIdDefs fe (SUC fuel) e = match getAppFn e with
    EConst c us -> (match source_indexedFind fe c with SOME (CIDefn cv v hint) ->
      (match source_lamProj 0 v with SOME (k,j) ->
        if k <= LENGTH (getAppArgs e) /\ LENGTH (getAppArgs e) = k then
          source_indexedUnwrapIdDefs fe fuel (source_getD (getAppArgs e) (k-1-j) e) else e
        | NONE -> e) | _ -> e) | _ -> e)`;;
let SOURCE_INDEXED_PEEL_PIS_W = new_recursive_definition num_RECURSION
 `(!fe e. source_indexedPeelPisW fe 0 e = SOME (source_indexedUnwrapIdDefs fe 4 e)) /\
  (!n fe e. source_indexedPeelPisW fe (SUC n) e = match e with EForall A b -> source_indexedPeelPisW fe n b
    | _ -> (match source_indexedUnwrapIdDefs fe 4 e with EForall A b -> source_indexedPeelPisW fe n b | _ -> NONE))`;;
let SOURCE_INDEXED_HEAD_TYPE_PW = new_definition
 `source_indexedHeadTypePW fe root d e n = match e with
    EConst c us -> (match source_indexedFind fe c with SOME ci -> let cv = toConstantVal ci in
      if LENGTH us = LENGTH (cv_lparams cv) then source_mapPW (cv_lparams cv) us
        (source_residualPW (source_indexedPeelPisW fe n (cv_type cv))) else NONE | NONE -> NONE)
    | EFVar i ty -> source_residualPW (source_indexedPeelPisW fe n ty)
    | EBVar i -> if i<d then (match source_binderDom (d-1-i) root with
        SOME D -> source_residualPW (source_indexedPeelPisW fe n D) | NONE -> NONE) else NONE
    | _ -> NONE`;;
let SOURCE_INDEXED_TYPE_SORT_PW_GO = new_recursive_definition expr_RECURSION
 `(!fe root d i. source_indexedTypeSortPWGo fe root d (EBVar i) = source_indexedHeadTypePW fe root d (getAppFn (EBVar i)) (source_numArgs (EBVar i))) /\
  (!fe root d i ty. source_indexedTypeSortPWGo fe root d (EFVar i ty) = source_indexedHeadTypePW fe root d (getAppFn (EFVar i ty)) (source_numArgs (EFVar i ty))) /\
  (!fe root d u. source_indexedTypeSortPWGo fe root d (ESort u) = SOME NONE) /\
  (!fe root d c us. source_indexedTypeSortPWGo fe root d (EConst c us) = source_indexedHeadTypePW fe root d (getAppFn (EConst c us)) (source_numArgs (EConst c us))) /\
  (!fe root d f a. source_indexedTypeSortPWGo fe root d (EApp f a) = source_indexedHeadTypePW fe root d (getAppFn (EApp f a)) (source_numArgs (EApp f a))) /\
  (!fe root d A b. source_indexedTypeSortPWGo fe root d (ELam A b) = source_indexedHeadTypePW fe root d (getAppFn (ELam A b)) (source_numArgs (ELam A b))) /\
  (!fe root d A b. source_indexedTypeSortPWGo fe root d (EForall A b) = source_indexedTypeSortPWGo fe root (SUC d) b) /\
  (!fe root d A v b. source_indexedTypeSortPWGo fe root d (ELet A v b) = source_indexedHeadTypePW fe root d (getAppFn (ELet A v b)) (source_numArgs (ELet A v b))) /\
  (!fe root d l. source_indexedTypeSortPWGo fe root d (ELit l) = source_indexedHeadTypePW fe root d (getAppFn (ELit l)) (source_numArgs (ELit l))) /\
  (!fe root d sn i e. source_indexedTypeSortPWGo fe root d (EProj sn i e) = source_indexedHeadTypePW fe root d (getAppFn (EProj sn i e)) (source_numArgs (EProj sn i e)))`;;
let SOURCE_INDEXED_TYPE_SORT_PW = new_definition
 `source_indexedTypeSortPW fe ty = source_indexedTypeSortPWGo fe ty 0 ty`;;
let SOURCE_INDEXED_HEAD_PROOF_PW = new_definition
 `source_indexedHeadProofPW fe e = match e with
    EConst c us -> (match source_indexedFind fe c with SOME ci -> let cv=toConstantVal ci in
      if LENGTH us=LENGTH (cv_lparams cv) then source_mapPW (cv_lparams cv) us (source_indexedTypeSortPW fe (cv_type cv)) else NONE | NONE -> NONE)
    | EFVar i ty -> source_indexedTypeSortPW fe ty
    | ESort u -> SOME NONE | EForall A b -> SOME NONE | ELit l -> SOME NONE
    | EProj sn i sub -> (match source_indexedFindTable fe sn with SOME tbl ->
        if i < source_tableNumFields tbl then (match source_indexedTypeSortPW fe
          (source_pe_body(source_tableEntry tbl i)) with
          SOME pw -> if pw=NONE then SOME pw else NONE | NONE -> NONE) else NONE | NONE -> NONE)
    | _ -> NONE`;;
let SOURCE_INDEXED_PROOF_PW = new_recursive_definition expr_RECURSION
 `(!fe i. source_indexedProofPW fe (EBVar i) = source_indexedHeadProofPW fe (EBVar i)) /\
  (!fe i ty. source_indexedProofPW fe (EFVar i ty) = source_indexedHeadProofPW fe (EFVar i ty)) /\
  (!fe u. source_indexedProofPW fe (ESort u) = source_indexedHeadProofPW fe (ESort u)) /\
  (!fe c us. source_indexedProofPW fe (EConst c us) = source_indexedHeadProofPW fe (EConst c us)) /\
  (!fe f a. source_indexedProofPW fe (EApp f a) = source_indexedProofPW fe f) /\
  (!fe A b. source_indexedProofPW fe (ELam A b) = source_indexedProofPW fe b) /\
  (!fe A b. source_indexedProofPW fe (EForall A b) = source_indexedHeadProofPW fe (EForall A b)) /\
  (!fe A v b. source_indexedProofPW fe (ELet A v b) = source_indexedProofPW fe b) /\
  (!fe l. source_indexedProofPW fe (ELit l) = source_indexedHeadProofPW fe (ELit l)) /\
  (!fe sn i e. source_indexedProofPW fe (EProj sn i e) = source_indexedHeadProofPW fe (EProj sn i e))`;;
let SOURCE_INDEXED_NOT_PROOF_FAST = new_definition
 `source_indexedNotProofFast fe e <=> match source_indexedProofPW fe e with SOME pw -> ~(pw=SOME []) | NONE -> F`;;
let SOURCE_INDEXED_IS_PROOF_FAST = new_definition
 `source_indexedIsProofFast fe e <=> source_indexedProofPW fe e = SOME (SOME [])`;;
let SOURCE_INDEXED_UNWRAP_ID_EQ = prove
 (`!fuel fe env e.(!name.source_indexedFind fe name=Env_find env name) ==>
   source_indexedUnwrapIdDefs fe fuel e=source_unwrapIdDefs env fuel e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_UNWRAP_ID_DEFS;SOURCE_UNWRAP_ID_DEFS] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_INDEXED_PEEL_PIS_EQ = prove
 (`!n fe env e.(!name.source_indexedFind fe name=Env_find env name) ==>
   source_indexedPeelPisW fe n e=source_peelPisW env n e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_PEEL_PIS_W;SOURCE_PEEL_PIS_W;SOURCE_INDEXED_UNWRAP_ID_EQ] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_INDEXED_HEAD_TYPE_PW_EQ = prove
 (`!fe env root d e n.(!name.source_indexedFind fe name=Env_find env name) ==>
   source_indexedHeadTypePW fe root d e n=source_headTypePW env root d e n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_HEAD_TYPE_PW;SOURCE_HEAD_TYPE_PW;SOURCE_INDEXED_PEEL_PIS_EQ]);;
let SOURCE_INDEXED_TYPE_SORT_GO_EQ = prove
 (`!e fe env root d.(!name.source_indexedFind fe name=Env_find env name) ==>
   source_indexedTypeSortPWGo fe root d e=source_typeSortPWGo env root d e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_TYPE_SORT_PW_GO;SOURCE_TYPE_SORT_PW_GO;SOURCE_INDEXED_HEAD_TYPE_PW_EQ]);;
let SOURCE_INDEXED_TYPE_SORT_EQ = prove
 (`!fe env e.(!name.source_indexedFind fe name=Env_find env name) ==>
   source_indexedTypeSortPW fe e=source_typeSortPW env e`,
  SIMP_TAC[SOURCE_INDEXED_TYPE_SORT_PW;SOURCE_TYPE_SORT_PW;SOURCE_INDEXED_TYPE_SORT_GO_EQ]);;
let SOURCE_INDEXED_PROJECTION_PW_EQ = prove
 (`!fe env sn i.(!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) ==>
   (match source_indexedFindTable fe sn with SOME tbl->
    if i<source_tableNumFields tbl then
     (match source_indexedTypeSortPW fe(source_pe_body(source_tableEntry tbl i)) with
      SOME pw->if pw=NONE then SOME pw else NONE | NONE->NONE) else NONE | NONE->NONE)=
   (match Env_findProj env sn i with SOME entry->
    if i<source_pe_numfields entry then
     (match source_typeSortPW env(source_pe_body entry) with
      SOME pw->if pw=NONE then SOME pw else NONE | NONE->NONE) else NONE | NONE->NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_findProj env sn i=source_optionBind(source_indexedFindTable fe sn)
   (\tbl.if i<source_tableNumFields tbl then SOME(source_tableEntry tbl i)else NONE)`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_FIND_PROJ];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedFindTable fe sn`(cases "option")) THEN
  ASM_SIMP_TAC[SOURCE_OPTION_BIND;SOURCE_INDEXED_TYPE_SORT_EQ;SOURCE_TABLE_ENTRY;SOURCE_PE_NUMFIELDS] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_INDEXED_HEAD_PROOF_PW_EQ = prove
 (`!fe env e.(!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) ==>
   source_indexedHeadProofPW fe e=source_headProofPW env e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_HEAD_PROOF_PW;SOURCE_HEAD_PROOF_PW;
   SOURCE_INDEXED_TYPE_SORT_EQ;SOURCE_INDEXED_PROJECTION_PW_EQ]);;
let SOURCE_INDEXED_PROOF_PW_EQ = prove
 (`!e fe env.(!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) ==>
   source_indexedProofPW fe e=source_proofPW env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_PROOF_PW;SOURCE_PROOF_PW;SOURCE_INDEXED_HEAD_PROOF_PW_EQ]);;
let SOURCE_INDEXED_FAST_PROOF_EQ = prove
 (`!fe env.(!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) ==>
   (!e.source_indexedNotProofFast fe e=source_notProofFast env e) /\
   (!e.source_indexedIsProofFast fe e=source_isProofFast env e)`,
  SIMP_TAC[SOURCE_INDEXED_NOT_PROOF_FAST;SOURCE_NOT_PROOF_FAST;
   SOURCE_INDEXED_IS_PROOF_FAST;SOURCE_IS_PROOF_FAST;SOURCE_INDEXED_PROOF_PW_EQ]);;
let SOURCE_INDEXED_PROJECTION_NOT_POSITIVE = prove
 (`!fe sn i e.~source_indexedIsProofFast fe(EProj sn i e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_IS_PROOF_FAST;SOURCE_INDEXED_PROOF_PW;
   SOURCE_INDEXED_HEAD_PROOF_PW] THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedFindTable fe sn`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[distinctness "option";injectivity "option"]));;
let source_indexed_fast_prop_theorems=[
 "SOURCE_INDEXED_UNWRAP_ID_EQ",SOURCE_INDEXED_UNWRAP_ID_EQ;
 "SOURCE_INDEXED_PEEL_PIS_EQ",SOURCE_INDEXED_PEEL_PIS_EQ;
 "SOURCE_INDEXED_HEAD_TYPE_PW_EQ",SOURCE_INDEXED_HEAD_TYPE_PW_EQ;
 "SOURCE_INDEXED_TYPE_SORT_GO_EQ",SOURCE_INDEXED_TYPE_SORT_GO_EQ;
 "SOURCE_INDEXED_TYPE_SORT_EQ",SOURCE_INDEXED_TYPE_SORT_EQ;
 "SOURCE_INDEXED_PROJECTION_PW_EQ",SOURCE_INDEXED_PROJECTION_PW_EQ;
 "SOURCE_INDEXED_HEAD_PROOF_PW_EQ",SOURCE_INDEXED_HEAD_PROOF_PW_EQ;
 "SOURCE_INDEXED_PROOF_PW_EQ",SOURCE_INDEXED_PROOF_PW_EQ;
 "SOURCE_INDEXED_FAST_PROOF_EQ",SOURCE_INDEXED_FAST_PROOF_EQ;
 "SOURCE_INDEXED_PROJECTION_NOT_POSITIVE",SOURCE_INDEXED_PROJECTION_NOT_POSITIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED FAST PROP VERIFIED] %s\n%!" name)source_indexed_fast_prop_theorems;;
