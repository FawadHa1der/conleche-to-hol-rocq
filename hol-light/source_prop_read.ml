(* Pinned fast proposition readers, on the existing flattened projection
   environment. Equality to whole-table lookup requires the table representation
   invariant; projection results retain the source's negative-only arm. *)
open Con_leche;;
open Level_zeroness;;
open Source_inference;;
let SOURCE_BINDER_DOM = new_recursive_definition num_RECURSION
 `(!e. source_binderDom 0 e = match e with EForall A b -> SOME A | _ -> NONE) /\
  (!n e. source_binderDom (SUC n) e = match e with EForall A b -> source_binderDom n b | _ -> NONE)`;;
let SOURCE_GET_D = new_recursive_definition list_RECURSION
 `(!i:num. !d:kexpr. source_getD [] i d = d) /\
  (!h t i d. source_getD (CONS h t) i d = if i=0 then h else source_getD t (PRE i) d)`;;
let SOURCE_RESIDUAL_PW = new_definition
 `source_residualPW e = match e with SOME (ESort u) -> SOME (uc_zeroness u) | _ -> NONE`;;
let SOURCE_NUM_ARGS = new_recursive_definition expr_RECURSION
 `(! i. source_numArgs  (EBVar i) = 0) /\
  (! i ty. source_numArgs  (EFVar i ty) = 0) /\
  (! u. source_numArgs  (ESort u) = 0) /\
  (! c us. source_numArgs  (EConst c us) = 0) /\
  (! f a. source_numArgs  (EApp f a) = SUC (source_numArgs f)) /\
  (! A b. source_numArgs  (ELam A b) = 0) /\
  (! A b. source_numArgs  (EForall A b) = 0) /\
  (! A v b. source_numArgs  (ELet A v b) = 0) /\
  (! l. source_numArgs  (ELit l) = 0) /\
  (! sn i e. source_numArgs  (EProj sn i e) = 0)`;;
let SOURCE_LAM_PROJ = new_recursive_definition expr_RECURSION
 `(!k i. source_lamProj k (EBVar i) = if i<k then SOME (k,i) else NONE) /\
  (!k i ty. source_lamProj k (EFVar i ty) = NONE) /\
  (!k u. source_lamProj k (ESort u) = NONE) /\
  (!k c us. source_lamProj k (EConst c us) = NONE) /\
  (!k f a. source_lamProj k (EApp f a) = NONE) /\
  (!k A b. source_lamProj k (ELam A b) = source_lamProj (SUC k) b) /\
  (!k A b. source_lamProj k (EForall A b) = NONE) /\
  (!k A v b. source_lamProj k (ELet A v b) = NONE) /\
  (!k l. source_lamProj k (ELit l) = NONE) /\
  (!k sn i e. source_lamProj k (EProj sn i e) = NONE)`;;
let SOURCE_UNWRAP_ID_DEFS = new_recursive_definition num_RECURSION
 `(!env e. source_unwrapIdDefs env 0 e = e) /\
  (!fuel env e. source_unwrapIdDefs env (SUC fuel) e = match getAppFn e with
    EConst c us -> (match Env_find env c with SOME (CIDefn cv v hint) ->
      (match source_lamProj 0 v with SOME (k,j) ->
        if k <= LENGTH (getAppArgs e) /\ LENGTH (getAppArgs e) = k then
          source_unwrapIdDefs env fuel (source_getD (getAppArgs e) (k-1-j) e) else e
        | NONE -> e) | _ -> e) | _ -> e)`;;
let SOURCE_PEEL_PIS_W = new_recursive_definition num_RECURSION
 `(!env e. source_peelPisW env 0 e = SOME (source_unwrapIdDefs env 4 e)) /\
  (!n env e. source_peelPisW env (SUC n) e = match e with EForall A b -> source_peelPisW env n b
    | _ -> (match source_unwrapIdDefs env 4 e with EForall A b -> source_peelPisW env n b | _ -> NONE))`;;
let SOURCE_MAP_PW = new_recursive_definition option_RECURSION
 `(source_mapPW ps us NONE = NONE) /\ (!pw. source_mapPW ps us (SOME pw) = SOME (uc_substPW ps us pw))`;;
let SOURCE_HEAD_TYPE_PW = new_definition
 `source_headTypePW env root d e n = match e with
    EConst c us -> (match Env_find env c with SOME ci -> let cv = toConstantVal ci in
      if LENGTH us = LENGTH (cv_lparams cv) then source_mapPW (cv_lparams cv) us
        (source_residualPW (source_peelPisW env n (cv_type cv))) else NONE | NONE -> NONE)
    | EFVar i ty -> source_residualPW (source_peelPisW env n ty)
    | EBVar i -> if i<d then (match source_binderDom (d-1-i) root with
        SOME D -> source_residualPW (source_peelPisW env n D) | NONE -> NONE) else NONE
    | _ -> NONE`;;
let SOURCE_TYPE_SORT_PW_GO = new_recursive_definition expr_RECURSION
 `(!env root d i. source_typeSortPWGo env root d (EBVar i) = source_headTypePW env root d (getAppFn (EBVar i)) (source_numArgs (EBVar i))) /\
  (!env root d i ty. source_typeSortPWGo env root d (EFVar i ty) = source_headTypePW env root d (getAppFn (EFVar i ty)) (source_numArgs (EFVar i ty))) /\
  (!env root d u. source_typeSortPWGo env root d (ESort u) = SOME NONE) /\
  (!env root d c us. source_typeSortPWGo env root d (EConst c us) = source_headTypePW env root d (getAppFn (EConst c us)) (source_numArgs (EConst c us))) /\
  (!env root d f a. source_typeSortPWGo env root d (EApp f a) = source_headTypePW env root d (getAppFn (EApp f a)) (source_numArgs (EApp f a))) /\
  (!env root d A b. source_typeSortPWGo env root d (ELam A b) = source_headTypePW env root d (getAppFn (ELam A b)) (source_numArgs (ELam A b))) /\
  (!env root d A b. source_typeSortPWGo env root d (EForall A b) = source_typeSortPWGo env root (SUC d) b) /\
  (!env root d A v b. source_typeSortPWGo env root d (ELet A v b) = source_headTypePW env root d (getAppFn (ELet A v b)) (source_numArgs (ELet A v b))) /\
  (!env root d l. source_typeSortPWGo env root d (ELit l) = source_headTypePW env root d (getAppFn (ELit l)) (source_numArgs (ELit l))) /\
  (!env root d sn i e. source_typeSortPWGo env root d (EProj sn i e) = source_headTypePW env root d (getAppFn (EProj sn i e)) (source_numArgs (EProj sn i e)))`;;
let SOURCE_TYPE_SORT_PW = new_definition
 `source_typeSortPW env ty = source_typeSortPWGo env ty 0 ty`;;
let SOURCE_HEAD_PROOF_PW = new_definition
 `source_headProofPW env e = match e with
    EConst c us -> (match Env_find env c with SOME ci -> let cv=toConstantVal ci in
      if LENGTH us=LENGTH (cv_lparams cv) then source_mapPW (cv_lparams cv) us (source_typeSortPW env (cv_type cv)) else NONE | NONE -> NONE)
    | EFVar i ty -> source_typeSortPW env ty
    | ESort u -> SOME NONE | EForall A b -> SOME NONE | ELit l -> SOME NONE
    | EProj sn i sub -> (match Env_findProj env sn i with SOME entry ->
        if i < source_pe_numfields entry then (match source_typeSortPW env (source_pe_body entry) with
          SOME pw -> if pw=NONE then SOME pw else NONE | NONE -> NONE) else NONE | NONE -> NONE)
    | _ -> NONE`;;
let SOURCE_PROOF_PW = new_recursive_definition expr_RECURSION
 `(!env i. source_proofPW env (EBVar i) = source_headProofPW env (EBVar i)) /\
  (!env i ty. source_proofPW env (EFVar i ty) = source_headProofPW env (EFVar i ty)) /\
  (!env u. source_proofPW env (ESort u) = source_headProofPW env (ESort u)) /\
  (!env c us. source_proofPW env (EConst c us) = source_headProofPW env (EConst c us)) /\
  (!env f a. source_proofPW env (EApp f a) = source_proofPW env f) /\
  (!env A b. source_proofPW env (ELam A b) = source_proofPW env b) /\
  (!env A b. source_proofPW env (EForall A b) = source_headProofPW env (EForall A b)) /\
  (!env A v b. source_proofPW env (ELet A v b) = source_proofPW env b) /\
  (!env l. source_proofPW env (ELit l) = source_headProofPW env (ELit l)) /\
  (!env sn i e. source_proofPW env (EProj sn i e) = source_headProofPW env (EProj sn i e))`;;
let SOURCE_NOT_PROOF_FAST = new_definition
 `source_notProofFast env e <=> match source_proofPW env e with SOME pw -> ~(pw=SOME []) | NONE -> F`;;
let SOURCE_IS_PROOF_FAST = new_definition
 `source_isProofFast env e <=> source_proofPW env e = SOME (SOME [])`;;
let SOURCE_FAST_ARMS_EXCLUSIVE = prove
 (`!env e. ~(source_notProofFast env e /\ source_isProofFast env e)`,
  REWRITE_TAC[SOURCE_NOT_PROOF_FAST; SOURCE_IS_PROOF_FAST] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `source_proofPW env e` (cases "option")) THEN
  REWRITE_TAC[injectivity "option"; distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_FAST_UNKNOWN = prove
 (`!env e. source_proofPW env e = NONE ==> ~source_notProofFast env e /\ ~source_isProofFast env e`,
  SIMP_TAC[SOURCE_NOT_PROOF_FAST; SOURCE_IS_PROOF_FAST; distinctness "option"]);;
let SOURCE_FAST_POSITIVE_DATUM = prove
 (`!env e phi. source_isProofFast env e ==> ?pw. source_proofPW env e=SOME pw /\ uc_pwHolds phi pw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IS_PROOF_FAST] THEN DISCH_TAC THEN
  EXISTS_TAC `SOME ([]:kname list)` THEN ASM_REWRITE_TAC[UC_PW_HOLDS; ALL]);;
let SOURCE_FAST_SORT_NEGATIVE = prove
 (`!env u. source_notProofFast env (ESort u) /\ ~source_isProofFast env (ESort u)`,
  REWRITE_TAC[SOURCE_NOT_PROOF_FAST; SOURCE_IS_PROOF_FAST; SOURCE_PROOF_PW; SOURCE_HEAD_PROOF_PW;
    injectivity "option"; distinctness "option"]);;
let SOURCE_FAST_PROJECTION_NOT_POSITIVE = prove
 (`!env sn i sub. ~source_isProofFast env (EProj sn i sub)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IS_PROOF_FAST; SOURCE_PROOF_PW; SOURCE_HEAD_PROOF_PW] THEN
  MP_TAC(ISPEC `Env_findProj env sn i` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN
  MP_TAC(ISPEC `source_typeSortPW env (source_pe_body a)` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"; distinctness "option"]);;
let source_prop_read_theorems = [
 "SOURCE_FAST_ARMS_EXCLUSIVE",SOURCE_FAST_ARMS_EXCLUSIVE;
 "SOURCE_FAST_UNKNOWN",SOURCE_FAST_UNKNOWN;
 "SOURCE_FAST_POSITIVE_DATUM",SOURCE_FAST_POSITIVE_DATUM;
 "SOURCE_FAST_SORT_NEGATIVE",SOURCE_FAST_SORT_NEGATIVE;
 "SOURCE_FAST_PROJECTION_NOT_POSITIVE",SOURCE_FAST_PROJECTION_NOT_POSITIVE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP READ VERIFIED] %s\n%!" name) source_prop_read_theorems;;
