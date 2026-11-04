(* Complete positive type-sort semantics, including every dependent fibre. *)
open Con_leche;;
open Level_zeroness;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_claims;;
open Source_io_app;;
open Source_prop_read;;
open Source_prop_binder;;
open Source_iota_fit;;
open Source_type_head;;
let SOURCE_TYPE_SORT_DEPTH = new_recursive_definition expr_RECURSION
 `(!i. source_typeSortDepth (EBVar i)=0) /\
  (!i ty. source_typeSortDepth (EFVar i ty)=0) /\
  (!u. source_typeSortDepth (ESort u)=0) /\
  (!c us. source_typeSortDepth (EConst c us)=0) /\
  (!f a. source_typeSortDepth (EApp f a)=0) /\
  (!A b. source_typeSortDepth (ELam A b)=0) /\
  (!A B. source_typeSortDepth (EForall A B)=SUC (source_typeSortDepth B)) /\
  (!A v b. source_typeSortDepth (ELet A v b)=0) /\
  (!l. source_typeSortDepth (ELit l)=0) /\
  (!sn i e. source_typeSortDepth (EProj sn i e)=0)`;;
let SOURCE_TYPE_SORT_DEPTH_OPEN = prove
 (`!e i A k. source_typeSortDepth (source_inst1 (EFVar i A) k e)=source_typeSortDepth e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INST1; SOURCE_TYPE_SORT_DEPTH] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[SOURCE_TYPE_SORT_DEPTH]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_READER_GOOD_OPEN = prove
 (`!S cval env phi d Gamma rho A B x. source_iotaGood S cval env phi d Gamma rho (EForall A B) /\
    GSat S cval env Gamma phi rho /\ source_gradedTy S cval env phi rho (source_readAt d (EForall A B)) /\
    st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
    source_iotaGood S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (vpush x rho) (source_inst1 (EFVar d A) 0 B) /\
    GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho) /\
    source_gradedTy S cval env phi (vpush x rho) (source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B)) /\
    source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B)=source_closeN d 1 B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_FRAME_PI_PARTS; SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI; SOURCE_GRADEDTY] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (EForall A B)) phi rho`))) THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B)=source_closeN d 1 B` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE] (ISPECL [`B:kexpr`;`d:num`;`A:kexpr`;`0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSAT_CONS] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]]);;
let SOURCE_READER_PI_PROP = prove
 (`!S cval env phi d rho A B. SetTheory S /\
    (!x. st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
      st_mem S (interp S cval env (source_closeN d 1 B) phi (vpush x rho)) (st_typeU S 0)) ==>
    st_mem S (interp S cval env (source_readAt d (EForall A B)) phi rho) (st_typeU S 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  SUBGOAL_THEN `!x. st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
    st_mem S (interp S cval env (source_closeN d 1 B) phi (vpush x rho)) (st_univ S 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[st_typeU]; ALL_TAC] THEN
  ASM_SIMP_TAC[ST_PIV_TRUE; st_typeU; ST_TRUTHVAL_MEM_UNIV_ZERO]);;
let source_type_sort_head_tac : tactic =
  MATCH_MP_TAC SOURCE_TYPE_SORT_HEAD THEN MAP_EVERY EXISTS_TAC [`Gamma:kexpr list`;`pw:(kname list) option`] THEN
  ASM_REWRITE_TAC[distinctness "kexpr"];;
let SOURCE_TYPE_SORT_BOUNDED = prove
 (`!n S cval env phi d Gamma rho ty pw. source_typeSortDepth ty<n /\ SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    source_gradedTy S cval env phi rho (source_readAt d ty) /\ source_typeSortPW env ty=SOME pw /\ uc_pwHolds phi pw ==>
    st_mem S (interp S cval env (source_readAt d ty) phi rho) (st_typeU S 0)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN STRIP_TAC THENL
   [source_type_sort_head_tac;
    source_type_sort_head_tac;
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_TYPE_SORT_PW; SOURCE_TYPE_SORT_PW_GO; injectivity "option"]) THEN ASM_MESON_TAC[UC_PW_HOLDS];
    source_type_sort_head_tac;
    source_type_sort_head_tac;
    source_type_sort_head_tac;
    MATCH_MP_TAC SOURCE_READER_PI_PROP THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`a0:kexpr`;`a1:kexpr`;`x:V`] SOURCE_READER_GOOD_OPEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_TYPE_SORT_DEPTH; LT_SUC]) THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`SUC d`;`CONS (source_readAt d a0) Gamma`;`vpush x rho`;
      `source_inst1 (EFVar d a0) 0 a1`;`pw:(kname list) option`] ih) THEN
    ASM_REWRITE_TAC[SOURCE_TYPE_SORT_DEPTH_OPEN] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SOURCE_TYPE_SORT_FORALL_OPEN THEN ASM_REWRITE_TAC[];
    source_type_sort_head_tac;
    source_type_sort_head_tac;
    source_type_sort_head_tac]));;
let SOURCE_TYPE_SORT_POSITIVE = prove
 (`!S cval env phi d Gamma rho ty pw. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    source_gradedTy S cval env phi rho (source_readAt d ty) /\ source_typeSortPW env ty=SOME pw /\ uc_pwHolds phi pw ==>
    st_mem S (interp S cval env (source_readAt d ty) phi rho) (st_typeU S 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TYPE_SORT_BOUNDED THEN
  MAP_EVERY EXISTS_TAC [`SUC (source_typeSortDepth ty)`;`Gamma:kexpr list`;`pw:(kname list) option`] THEN
  ASM_REWRITE_TAC[LT]);;
let source_type_sort_theorems = [
 "SOURCE_TYPE_SORT_DEPTH_OPEN",SOURCE_TYPE_SORT_DEPTH_OPEN;
 "SOURCE_READER_GOOD_OPEN",SOURCE_READER_GOOD_OPEN;
 "SOURCE_READER_PI_PROP",SOURCE_READER_PI_PROP;
 "SOURCE_TYPE_SORT_BOUNDED",SOURCE_TYPE_SORT_BOUNDED;
 "SOURCE_TYPE_SORT_POSITIVE",SOURCE_TYPE_SORT_POSITIVE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TYPE SORT VERIFIED] %s\n%!" name) source_type_sort_theorems;;
