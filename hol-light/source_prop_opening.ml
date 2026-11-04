(* Binder opening for the exact positive type-sort reader. *)
open Con_leche;;
open Source_syntax;;
open Source_prop_read;;
open Source_prop_inst;;
open Source_prop_wrappers;;
open Source_identity_reduction;;
let SOURCE_NUM_ARGS_INST_NE = prove
 (`!e v k. ~(getAppFn e=EBVar k) ==> source_numArgs (source_inst1 v k e)=source_numArgs e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1; getAppFn; SOURCE_NUM_ARGS; injectivity "kexpr"; distinctness "kexpr"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_NUM_ARGS]) THEN MESON_TAC[]);;
let SOURCE_HEAD_INST_NE = prove
 (`!e v k. ~(getAppFn e=EBVar k) ==> getAppFn (source_inst1 v k e)=source_inst1 v k (getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1; getAppFn; injectivity "kexpr"; distinctness "kexpr"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[getAppFn]) THEN MESON_TAC[]);;
let SOURCE_HEAD_INST_FVAR = prove
 (`!e i A j. getAppFn e=EBVar j ==>
    source_numArgs (source_inst1 (EFVar i A) j e)=source_numArgs e /\ getAppFn (source_inst1 (EFVar i A) j e)=EFVar i A`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[getAppFn; injectivity "kexpr"; distinctness "kexpr"] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INST1; SOURCE_NUM_ARGS; getAppFn] THEN ASM_MESON_TAC[]);;
let SOURCE_TYPE_SORT_GO_HEAD = prove
 (`!env root e d. (!A B. ~(e=EForall A B)) /\ (!u. ~(e=ESort u)) ==>
    source_typeSortPWGo env root d e=source_headTypePW env root d (getAppFn e) (source_numArgs e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_TYPE_SORT_PW_GO; getAppFn; SOURCE_NUM_ARGS; distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_NONPI_OPEN = prove
 (`!e i A j. (!D B. ~(e=EForall D B)) ==> !D B. ~(source_inst1 (EFVar i A) j e=EForall D B)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST1; distinctness "kexpr"; injectivity "kexpr"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "kexpr"]) THEN MESON_TAC[]);;
let SOURCE_NONSORT_OPEN = prove
 (`!e i A j. (!u. ~(e=ESort u)) ==> !u. ~(source_inst1 (EFVar i A) j e=ESort u)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST1; distinctness "kexpr"; injectivity "kexpr"] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "kexpr"]) THEN MESON_TAC[]);;
let source_prop_opening_theorems = [
 "SOURCE_NUM_ARGS_INST_NE",SOURCE_NUM_ARGS_INST_NE;
 "SOURCE_HEAD_INST_NE",SOURCE_HEAD_INST_NE;
 "SOURCE_HEAD_INST_FVAR",SOURCE_HEAD_INST_FVAR;
 "SOURCE_TYPE_SORT_GO_HEAD",SOURCE_TYPE_SORT_GO_HEAD;
 "SOURCE_NONPI_OPEN",SOURCE_NONPI_OPEN;
 "SOURCE_NONSORT_OPEN",SOURCE_NONSORT_OPEN];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP OPENING VERIFIED] %s\n%!" name) source_prop_opening_theorems;;
