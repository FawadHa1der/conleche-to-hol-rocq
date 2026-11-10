(* Hereditary application grading is preserved by exact source substitution;
   the inserted argument slots retain their original semantic values. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_list_inst;;
open Source_bulk_syntax;;
open Source_bulk_reading;;
let SOURCE_BULK_GRADED_VALUES = new_definition
 `source_bulkGradedValues S cval env phi vs d k rho <=>
   ALL(\v. GradedDenoted S cval env(source_readAt d v)phi(shiftE k 0 rho))vs`;;
let SOURCE_BULK_GRADED_PUSH = prove
 (`!S cval env phi vs d k rho x. source_bulkGradedValues S cval env phi vs d(SUC k)(vpush x rho) <=>
   source_bulkGradedValues S cval env phi vs d k rho`,
  REWRITE_TAC[SOURCE_BULK_GRADED_VALUES;SOURCE_BULK_SHIFT_PUSH]);;
let SOURCE_BULK_GRADED_NTH = prove
 (`!S cval env phi vs d k rho j. source_bulkGradedValues S cval env phi vs d k rho /\ j<LENGTH vs ==>
   GradedDenoted S cval env(source_readAt d(source_nth j vs))phi(shiftE k 0 rho)`,
  REWRITE_TAC[SOURCE_BULK_GRADED_VALUES;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_NTH_MEM]);;
let SOURCE_BULK_GRADING = prove
 (`!e S cval env phi vs d k rho. source_fvarRange e=0 /\ ALL(\v. source_bvarBound v=0)vs /\
   source_bulkGradedValues S cval env phi vs d k rho ==>
   (GradedDenoted S cval env(source_closeN d k(source_instantiateList vs e k))phi rho <=>
    GradedDenoted S cval env e phi(source_bulkRho S cval env phi vs d k rho))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;LEVEL_MAX_ZERO;NOT_SUC] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;
   SOURCE_INSTANTIATE_LIST_APP;SOURCE_INSTANTIATE_LIST_LAM;SOURCE_INSTANTIATE_LIST_PI;
   SOURCE_INSTANTIATE_LIST_LET;SOURCE_INSTANTIATE_LIST_LIT;SOURCE_INSTANTIATE_LIST_PROJ;
   SOURCE_CLOSEN;GradedDenoted;SOURCE_BULK_READING;SOURCE_BULK_GRADED_PUSH;SOURCE_BULK_RHO_PUSH] THEN
  ASM_SIMP_TAC[SOURCE_BULK_CLOSE_BVAR] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[GradedDenoted]) THEN
  REWRITE_TAC[GRADED_LIFTN] THEN ASM_MESON_TAC[SOURCE_BULK_GRADED_NTH]);;
let SOURCE_BULK_RHO_ZERO = prove
 (`!S cval env phi vs d rho i. source_bulkRho S cval env phi vs d 0 rho i=
   if i<LENGTH vs then interp S cval env(source_readAt d(source_nth i vs))phi rho else rho(i-LENGTH vs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BULK_RHO;LT;SUB_0] THEN
  SUBGOAL_THEN `shiftE 0 0(rho:num->V)=rho` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SHIFTE_ZERO];REWRITE_TAC[]]);;
let SOURCE_BULK_READING_ZERO = prove
 (`!e S cval env phi vs d rho. source_fvarRange e=0 /\ ALL(\v. source_bvarBound v=0)vs ==>
   interp S cval env(source_readAt d(source_instantiateList vs e 0))phi rho=
   interp S cval env e phi(source_bulkRho S cval env phi vs d 0 rho)`,
  REWRITE_TAC[SOURCE_READ_AT] THEN MESON_TAC[SOURCE_BULK_READING]);;
let SOURCE_BULK_GRADING_ZERO = prove
 (`!e S cval env phi vs d rho. source_fvarRange e=0 /\ ALL(\v. source_bvarBound v=0)vs /\
   ALL(\v. GradedDenoted S cval env(source_readAt d v)phi rho)vs ==>
   (GradedDenoted S cval env(source_readAt d(source_instantiateList vs e 0))phi rho <=>
    GradedDenoted S cval env e phi(source_bulkRho S cval env phi vs d 0 rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THEN
  MATCH_MP_TAC SOURCE_BULK_GRADING THEN ASM_REWRITE_TAC[SOURCE_BULK_GRADED_VALUES] THEN
  SUBGOAL_THEN `shiftE 0 0(rho:num->V)=rho` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SHIFTE_ZERO];ASM_REWRITE_TAC[]]);;
let source_bulk_grading_theorems = [
 "SOURCE_BULK_GRADED_PUSH",SOURCE_BULK_GRADED_PUSH;
 "SOURCE_BULK_GRADED_NTH",SOURCE_BULK_GRADED_NTH;
 "SOURCE_BULK_GRADING",SOURCE_BULK_GRADING;
 "SOURCE_BULK_RHO_ZERO",SOURCE_BULK_RHO_ZERO;
 "SOURCE_BULK_READING_ZERO",SOURCE_BULK_READING_ZERO;
 "SOURCE_BULK_GRADING_ZERO",SOURCE_BULK_GRADING_ZERO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BULK GRADING VERIFIED] %s\n%!" name)source_bulk_grading_theorems;;
