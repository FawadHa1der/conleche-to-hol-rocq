(* Positive type-sort answers survive actual dependent-binder opening. *)
open Con_leche;;
open Source_syntax;;
open Source_prop_read;;
open Source_prop_inst;;
open Source_prop_wrappers;;
open Source_prop_opening;;
open Source_identity_reduction;;
let SOURCE_NUM_ARGS_OPEN = prove
 (`!e i A j. source_numArgs (source_inst1 (EFVar i A) j e)=source_numArgs e`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `getAppFn e=EBVar j` THEN
  ASM_MESON_TAC[SOURCE_NUM_ARGS_INST_NE; SOURCE_HEAD_INST_FVAR]);;
let SOURCE_HEAD_OPEN = prove
 (`!e i A j. getAppFn (source_inst1 (EFVar i A) j e)=source_inst1 (EFVar i A) j (getAppFn e)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `getAppFn e=EBVar j` THENL
   [ASM_REWRITE_TAC[SOURCE_INST1] THEN ASM_MESON_TAC[SOURCE_HEAD_INST_FVAR];
    MATCH_MP_TAC SOURCE_HEAD_INST_NE THEN ASM_REWRITE_TAC[]]);;
let SOURCE_HEAD_TYPE_OPEN_BVAR = prove
 (`!env A B i j k n pw. source_headTypePW env (EForall A B) (SUC j) (EBVar k) n=SOME pw ==>
    source_headTypePW env (source_inst1 (EFVar i A) 0 B) j (source_inst1 (EFVar i A) j (EBVar k)) n=SOME pw`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(k:num)=j` THENL
   [ASM_REWRITE_TAC[SOURCE_HEAD_TYPE_PW; SOURCE_INST1; LT; SUC_SUB1; SUB_REFL; SOURCE_BINDER_DOM]; ALL_TAC] THEN
  ASM_CASES_TAC `k<j` THENL
   [ALL_TAC; ASM_REWRITE_TAC[SOURCE_HEAD_TYPE_PW; LT; distinctness "option"]] THEN
  SUBGOAL_THEN `~(j<k)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_TRANS; LT_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_INST1; SOURCE_HEAD_TYPE_PW; LT; SUC_SUB1; SOURCE_SUB_LAST_INDEX; SOURCE_BINDER_DOM] THEN
  MP_TAC(ISPEC `source_binderDom (j-1-k) B` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `D:kexpr` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`j-1-k`;`B:kexpr`;`EFVar i A`;`0`;`D:kexpr`] SOURCE_BINDER_DOM_INST) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RESIDUAL_INST THEN ASM_REWRITE_TAC[]);;
let SOURCE_HEAD_TYPE_OPEN = prove
 (`!e env A B i j n pw. source_headTypePW env (EForall A B) (SUC j) e n=SOME pw ==>
    source_headTypePW env (source_inst1 (EFVar i A) 0 B) j (source_inst1 (EFVar i A) j e) n=SOME pw`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THENL
   [MATCH_ACCEPT_TAC SOURCE_HEAD_TYPE_OPEN_BVAR; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INST1; SOURCE_HEAD_TYPE_PW; distinctness "option"]);;
let SOURCE_TYPE_SORT_OPEN_HEAD = prove
 (`!env A B i e j pw. (!D E. ~(e=EForall D E)) /\ (!u. ~(e=ESort u)) /\
    source_typeSortPWGo env (EForall A B) (SUC j) e=SOME pw ==>
    source_typeSortPWGo env (source_inst1 (EFVar i A) 0 B) j (source_inst1 (EFVar i A) j e)=SOME pw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_TYPE_SORT_GO_HEAD; SOURCE_NONPI_OPEN; SOURCE_NONSORT_OPEN; SOURCE_NUM_ARGS_OPEN; SOURCE_HEAD_OPEN] THEN
  MATCH_MP_TAC SOURCE_HEAD_TYPE_OPEN THEN ASM_MESON_TAC[SOURCE_TYPE_SORT_GO_HEAD]);;
let SOURCE_TYPE_SORT_OPEN_GO = prove
 (`!e env A B i j pw. source_typeSortPWGo env (EForall A B) (SUC j) e=SOME pw ==>
    source_typeSortPWGo env (source_inst1 (EFVar i A) 0 B) j (source_inst1 (EFVar i A) j e)=SOME pw`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"];
    MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_TYPE_SORT_PW_GO]) THEN ASM_REWRITE_TAC[SOURCE_TYPE_SORT_PW_GO; SOURCE_INST1];
    MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"];
    MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"];
    MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_TYPE_SORT_PW_GO]) THEN REWRITE_TAC[SOURCE_TYPE_SORT_PW_GO; SOURCE_INST1] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"];
    MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"];
    MATCH_MP_TAC SOURCE_TYPE_SORT_OPEN_HEAD THEN ASM_REWRITE_TAC[distinctness "kexpr"]]);;
let SOURCE_TYPE_SORT_FORALL_OPEN = prove
 (`!env A B i pw. source_typeSortPW env (EForall A B)=SOME pw ==>
    source_typeSortPW env (source_inst1 (EFVar i A) 0 B)=SOME pw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TYPE_SORT_PW; SOURCE_TYPE_SORT_PW_GO] THEN
  MATCH_ACCEPT_TAC(SPECL [`B:kexpr`;`env:kenv`;`A:kexpr`;`B:kexpr`;`i:num`;`0`;`pw:(kname list) option`] SOURCE_TYPE_SORT_OPEN_GO));;
let source_prop_binder_theorems = [
 "SOURCE_NUM_ARGS_OPEN",SOURCE_NUM_ARGS_OPEN;
 "SOURCE_HEAD_OPEN",SOURCE_HEAD_OPEN;
 "SOURCE_HEAD_TYPE_OPEN_BVAR",SOURCE_HEAD_TYPE_OPEN_BVAR;
 "SOURCE_HEAD_TYPE_OPEN",SOURCE_HEAD_TYPE_OPEN;
 "SOURCE_TYPE_SORT_OPEN_HEAD",SOURCE_TYPE_SORT_OPEN_HEAD;
 "SOURCE_TYPE_SORT_OPEN_GO",SOURCE_TYPE_SORT_OPEN_GO;
 "SOURCE_TYPE_SORT_FORALL_OPEN",SOURCE_TYPE_SORT_FORALL_OPEN];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP BINDER VERIFIED] %s\n%!" name) source_prop_binder_theorems;;
