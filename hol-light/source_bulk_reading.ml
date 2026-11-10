(* Semantic reading of the exact source replacement vector. Bound-closed
   replacements may still contain source free variables, closed at depth d. *)
open Con_leche;;
open Source_syntax;;
open Source_list_inst;;
open Source_bulk_syntax;;
open Source_identity_reduction;;
let SOURCE_BULK_RHO = new_definition
 `source_bulkRho S cval env phi vs d k rho i = if i<k then rho i else if i-k<LENGTH vs then
   interp S cval env(source_readAt d(source_nth(i-k)vs))phi(shiftE k 0 rho) else rho(i-LENGTH vs)`;;
let SOURCE_BULK_SUB_SUC = prove
 (`!n j. n<=j ==> SUC j-n=SUC(j-n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(CHOOSE_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM ADD_SUC;ADD_SUB2]);;
let SOURCE_BULK_SHIFT_PUSH = prove
 (`!k x rho. shiftE(SUC k)0(vpush x rho)=shiftE k 0 rho`,
  REWRITE_TAC[FUN_EQ_THM;SHIFTE_SUCC_PUSH]);;
let SOURCE_BULK_RHO_PUSH = prove
 (`!S cval env phi vs d k rho x.
   source_bulkRho S cval env phi vs d(SUC k)(vpush x rho)=vpush x(source_bulkRho S cval env phi vs d k rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_BULK_RHO;LT_0;LT_SUC;SUB_SUC;vpush;SOURCE_BULK_SHIFT_PUSH] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  SUBGOAL_THEN `LENGTH(vs:kexpr list)<=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOT_LT;LE_TRANS;SOURCE_SUB_LE_SELF];
    ASM_SIMP_TAC[SOURCE_BULK_SUB_SUC;vpush]]);;
let SOURCE_BULK_CLOSE_BVAR = prove
 (`!vs d k i. ALL(\v. source_bvarBound v=0)vs ==>
   source_closeN d k(source_instantiateList vs(EBVar i)k)=
   if i<k then EBVar i else if i-k<LENGTH vs then
     liftN k 0(source_readAt d(source_nth(i-k)vs)) else EBVar(i-LENGTH vs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_BULK_BVAR] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CLOSEN]) THEN
  REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSED_LIFT THEN
  ASM_MESON_TAC[SOURCE_NTH_CLOSED]);;
let SOURCE_BULK_READING = prove
 (`!e S cval env phi vs d k rho. source_fvarRange e=0 /\ ALL(\v. source_bvarBound v=0)vs ==>
   interp S cval env(source_closeN d k(source_instantiateList vs e k))phi rho=
   interp S cval env e phi(source_bulkRho S cval env phi vs d k rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;LEVEL_MAX_ZERO;NOT_SUC] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;
   SOURCE_INSTANTIATE_LIST_APP;SOURCE_INSTANTIATE_LIST_LAM;SOURCE_INSTANTIATE_LIST_PI;
   SOURCE_INSTANTIATE_LIST_LET;SOURCE_INSTANTIATE_LIST_LIT;SOURCE_INSTANTIATE_LIST_PROJ;
   SOURCE_CLOSEN;interp;SOURCE_BULK_RHO_PUSH] THEN
  ASM_SIMP_TAC[SOURCE_BULK_CLOSE_BVAR;SOURCE_BULK_RHO] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[interp;INTERP_LIFTN]);;
let source_bulk_reading_theorems = [
 "SOURCE_BULK_SUB_SUC",SOURCE_BULK_SUB_SUC;
 "SOURCE_BULK_SHIFT_PUSH",SOURCE_BULK_SHIFT_PUSH;
 "SOURCE_BULK_RHO_PUSH",SOURCE_BULK_RHO_PUSH;
 "SOURCE_BULK_CLOSE_BVAR",SOURCE_BULK_CLOSE_BVAR;
 "SOURCE_BULK_READING",SOURCE_BULK_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BULK READING VERIFIED] %s\n%!" name)source_bulk_reading_theorems;;
