(* The exact two-variable context in the structural Nat certificates. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_defeq;;
open Source_literal_sound;;
let SOURCE_NAT_EQUATION_CONTEXT = new_definition
 `source_natEquationContext=[EConst natName [];EConst natName []]`;;
let SOURCE_NAT_LEAVES = new_definition
 `source_natLeaves e <=> !i ty. MEM(i,ty)(source_fvarLeaves e) ==> i<2 /\ ty=EConst natName []`;;
let SOURCE_NAT_CONTEXT_GRADE = prove
 (`!S cval env phi rho. SetTheory S /\ GradedEnvModel S env cval /\ source_monoDecl env natName (ESort(LSucc LZero)) ==>
   source_gradedTy S cval env phi rho (EConst natName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GInferSem S cval env [] (EConst natName [])(ESort(LSucc LZero))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; LEVEL_SUBST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`[]:kexpr list`;
    `EConst natName []`;`ESort(LSucc LZero)`;`phi:kname->num`;`rho:num->V`] GINFER_AT) THEN
  ASM_REWRITE_TAC[GSat; SOURCE_GRADEDTY; el 2(CONJUNCTS interp); LEVEL_EVAL] THEN
  ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let SOURCE_NAT_LEAF_INDEX = prove
 (`!i. i<2 ==> i=0 \/ i=1`,
  REWRITE_TAC[num_CONV `2`; ONE; LT] THEN MESON_TAC[]);;
let SOURCE_NAT_CONTEXT_OK = prove
 (`!S cval env phi e. source_natLeaves e ==> source_ctxOkS S cval env phi 2 source_natEquationContext e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_LEAVES; SOURCE_CTXOKS; SOURCE_NAT_EQUATION_CONTEXT; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<2 /\ ty=EConst natName []` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_WSCOPED] THEN EXISTS_TAC `EConst natName []` THEN
  MP_TAC(SPEC `i:num` SOURCE_NAT_LEAF_INDEX) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ctx_lookup; SOURCE_READ_AT; SOURCE_CLOSEN; liftN; interp] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NAT_CONTEXT_LEAVES = prove
 (`!S cval env phi rho e. SetTheory S /\ GradedEnvModel S env cval /\ source_monoDecl env natName (ESort(LSucc LZero)) /\
   source_natLeaves e ==> source_leavesGr S cval env phi 2 e rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_LEAVES; SOURCE_LEAVESGR] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ty=EConst natName []` SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN ASM_MESON_TAC[SOURCE_NAT_CONTEXT_GRADE]);;
let SOURCE_NAT_CONTEXT_EQUATION = prove
 (`!S cval env phi a b rho U. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env natName (ESort(LSucc LZero)) /\ source_defeqClaim S cval env phi 2 a b /\
   source_frame 2 a /\ source_frame 2 b /\ source_natLeaves a /\ source_natLeaves b /\
   GSat S cval env source_natEquationContext phi rho /\ st_IsTy S U /\
   GradedDenoted S cval env (source_readAt 2 a)phi rho /\ GradedDenoted S cval env (source_readAt 2 b)phi rho /\
   st_mem S (interp S cval env (source_readAt 2 a)phi rho)U /\ st_mem S (interp S cval env (source_readAt 2 b)phi rho)U ==>
   interp S cval env (source_readAt 2 a)phi rho=interp S cval env (source_readAt 2 b)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN
  MAP_EVERY EXISTS_TAC [`S:st_ops`;`U:V`] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `source_natEquationContext` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NAT_CONTEXT_OK; SOURCE_NAT_CONTEXT_LEAVES]);;
let SOURCE_NAT_CONTEXT_SAT = prove
 (`!S cval env phi rho. SetTheory S /\ GradedEnvModel S env cval /\ source_monoDecl env natName (ESort(LSucc LZero)) ==>
   (GSat S cval env source_natEquationContext phi rho <=>
    st_mem S (rho 0)(interp S cval env (EConst natName [])phi rho) /\
    st_mem S (rho 1)(interp S cval env (EConst natName [])phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_NAT_CONTEXT_GRADE) THEN
  ASM_REWRITE_TAC[SOURCE_GRADEDTY; SOURCE_NAT_EQUATION_CONTEXT; GSat; GradedDenoted; interp; shiftE; LT; ADD_CLAUSES] THEN MESON_TAC[]);;
let source_nat_context_theorems = [
 "SOURCE_NAT_CONTEXT_SAT",SOURCE_NAT_CONTEXT_SAT;
 "SOURCE_NAT_CONTEXT_GRADE",SOURCE_NAT_CONTEXT_GRADE;
 "SOURCE_NAT_LEAF_INDEX",SOURCE_NAT_LEAF_INDEX;
 "SOURCE_NAT_CONTEXT_OK",SOURCE_NAT_CONTEXT_OK;
 "SOURCE_NAT_CONTEXT_LEAVES",SOURCE_NAT_CONTEXT_LEAVES;
 "SOURCE_NAT_CONTEXT_EQUATION",SOURCE_NAT_CONTEXT_EQUATION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT CONTEXT VERIFIED] %s\n%!" name) source_nat_context_theorems;;
