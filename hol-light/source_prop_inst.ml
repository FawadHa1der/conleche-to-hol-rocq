(* Substitution facts for the exact fast proposition readers. A substituted
   bound-variable head is the sole exception to wrapper commutation. *)
open Con_leche;;
open Source_syntax;;
open Source_prop_read;;
let SOURCE_PROOF_DEPTH = new_recursive_definition expr_RECURSION
 `(!i. source_proofDepth (EBVar i)=0) /\
  (!i ty. source_proofDepth (EFVar i ty)=0) /\
  (!u. source_proofDepth (ESort u)=0) /\
  (!c us. source_proofDepth (EConst c us)=0) /\
  (!f a. source_proofDepth (EApp f a)=SUC (source_proofDepth f)) /\
  (!A b. source_proofDepth (ELam A b)=SUC (source_proofDepth b)) /\
  (!A B. source_proofDepth (EForall A B)=0) /\
  (!A v b. source_proofDepth (ELet A v b)=SUC (source_proofDepth b)) /\
  (!l. source_proofDepth (ELit l)=0) /\
  (!sn i e. source_proofDepth (EProj sn i e)=0)`;;
let SOURCE_PROOF_INST = prove
 (`!e env v k pw. source_proofPW env e=SOME pw ==>
    source_proofPW env (source_inst1 v k e)=SOME pw /\ source_proofDepth (source_inst1 v k e)=source_proofDepth e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROOF_PW; SOURCE_HEAD_PROOF_PW; SOURCE_INST1; SOURCE_PROOF_DEPTH; distinctness "option"] THEN
  MESON_TAC[]);;
let SOURCE_APP_INST_CONST = prove
 (`!e v k c us. getAppFn e=EConst c us ==> getAppFn (source_inst1 v k e)=EConst c us /\
    getAppArgs (source_inst1 v k e)=MAP (source_inst1 v k) (getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1; getAppFn; getAppArgs; MAP_APPEND; MAP; distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_APP_INST_NONCONST = prove
 (`!e v k. (!c us. ~(getAppFn e=EConst c us)) /\ ~(getAppFn e=EBVar k) ==>
    !c us. ~(getAppFn (source_inst1 v k e)=EConst c us)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1; getAppFn; distinctness "kexpr"; injectivity "kexpr"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[getAppFn; distinctness "kexpr"]) THEN MESON_TAC[]);;
let SOURCE_UNWRAP_NONCONST = prove
 (`!env fuel e. (!c us. ~(getAppFn e=EConst c us)) ==> source_unwrapIdDefs env (SUC fuel) e=e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS] THEN STRUCT_CASES_TAC(ISPEC `getAppFn e` (cases "kexpr")) THEN
  REWRITE_TAC[ distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_UNWRAP_NONCONST_INST = prove
 (`!env fuel e v k. (!c us. ~(getAppFn e=EConst c us)) ==>
    source_unwrapIdDefs env (SUC fuel) (source_inst1 v k e)=source_inst1 v k (source_unwrapIdDefs env (SUC fuel) e) \/
    getAppFn (source_unwrapIdDefs env (SUC fuel) e)=EBVar k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_UNWRAP_NONCONST] THEN
  ASM_CASES_TAC `getAppFn e=EBVar k` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_UNWRAP_NONCONST THEN ASM_MESON_TAC[SOURCE_APP_INST_NONCONST]);;
let SOURCE_GET_D_MAP = prove
 (`!xs f i d. source_getD (MAP f xs) i (f d)=f (source_getD xs i d)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GET_D; MAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_BINDER_DOM_INST = prove
 (`!j e v k D. source_binderDom j e=SOME D ==>
    source_binderDom j (source_inst1 v k e)=SOME (source_inst1 v (k+j) D)`,
  INDUCT_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_BINDER_DOM; SOURCE_INST1; distinctness "option"; injectivity "option"; ADD_CLAUSES] THEN MESON_TAC[];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_BINDER_DOM; SOURCE_INST1; distinctness "option"; injectivity "option"; ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a1:kexpr`;`v:kexpr`;`SUC k`;`D:kexpr`]) THEN REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[]]);;
let SOURCE_NUM_ARGS_LENGTH = prove
 (`!e. source_numArgs e=LENGTH (getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NUM_ARGS; getAppArgs; LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN MESON_TAC[]);;
let SOURCE_RESIDUAL_PW_INV = prove
 (`!opt pw. source_residualPW opt=SOME pw ==> ?u. opt=SOME (ESort u) /\ pw=uc_zeroness u`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:kexpr option` (cases "option")) THEN REWRITE_TAC[SOURCE_RESIDUAL_PW; distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr` (cases "kexpr")) THEN REWRITE_TAC[distinctness "option"; injectivity "option"] THEN MESON_TAC[]);;
let source_prop_inst_theorems = [
 "SOURCE_PROOF_INST",SOURCE_PROOF_INST;
 "SOURCE_APP_INST_CONST",SOURCE_APP_INST_CONST;
 "SOURCE_APP_INST_NONCONST",SOURCE_APP_INST_NONCONST;
 "SOURCE_UNWRAP_NONCONST",SOURCE_UNWRAP_NONCONST;
 "SOURCE_UNWRAP_NONCONST_INST",SOURCE_UNWRAP_NONCONST_INST;
 "SOURCE_GET_D_MAP",SOURCE_GET_D_MAP;
 "SOURCE_BINDER_DOM_INST",SOURCE_BINDER_DOM_INST;
 "SOURCE_NUM_ARGS_LENGTH",SOURCE_NUM_ARGS_LENGTH;
 "SOURCE_RESIDUAL_PW_INV",SOURCE_RESIDUAL_PW_INV];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP INST VERIFIED] %s\n%!" name) source_prop_inst_theorems;;
