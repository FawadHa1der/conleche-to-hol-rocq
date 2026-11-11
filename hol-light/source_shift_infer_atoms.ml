(* Atomic source inference is structurally equivariant, using actual stored
   declaration closure for constants and hereditary scope for variables. *)
open Con_leche;;
open Source_inference;;
open Source_value_scope;;
open Source_shift_calls;;
open Source_shift_leaves;;
let SOURCE_DEPTH_INFER_VARIABLE = prove
 (`!full r env p d i ty. source_frame d(EFVar i ty) ==>
   source_inferBody full r env(SUC d)(source_depthShift p(EFVar i ty))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(EFVar i ty))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<SUC d` ASSUME_TAC THENL [ASM_MESON_TAC[LT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_DEPTH_MAP;LT_SUC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN
  ASM_MESON_TAC[SOURCE_WSCOPED_RANGE;NOT_LE;LT_IMP_LE;LE_TRANS]);;
let SOURCE_DEPTH_INFER_CONSTANT = prove
 (`!full r env p d c us. source_envScoped env ==>
   source_inferBody full r env(SUC d)(source_depthShift p(EConst c us))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(EConst c us))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)(ISPEC `Env_find env c`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_UNKNOWN_CONST;SOURCE_GUARD;SOURCE_FAIL;SOURCE_BIND;SOURCE_DEPTH_MAP] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FAIL;SOURCE_BIND;SOURCE_DEPTH_MAP]) THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=0`
   SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_INSTANTIATE_CLOSED];REWRITE_TAC[LE_0]]);;
let SOURCE_DEPTH_INFER_LITERAL = prove
 (`!full r env p d lit.
   source_inferBody full r env(SUC d)(source_depthShift p(ELit lit))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(ELit lit))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `lit:kliteral`(cases "kliteral")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_SHIFT;SOURCE_FAIL]);;
let SOURCE_DEPTH_INFER_ATOMIC = prove
 (`(!full r env p d i.
    source_inferBody full r env(SUC d)(source_depthShift p(EBVar i))=
     source_depthMap(source_depthShift p)(source_inferBody full r env d(EBVar i))) /\
   (!full r env p d u.
    source_inferBody full r env(SUC d)(source_depthShift p(ESort u))=
     source_depthMap(source_depthShift p)(source_inferBody full r env d(ESort u)))`,
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY;SOURCE_DEPTH_MAP;SOURCE_FAIL]);;
let source_shift_infer_atoms_theorems = [
 "SOURCE_DEPTH_INFER_VARIABLE",SOURCE_DEPTH_INFER_VARIABLE;
 "SOURCE_DEPTH_INFER_CONSTANT",SOURCE_DEPTH_INFER_CONSTANT;
 "SOURCE_DEPTH_INFER_LITERAL",SOURCE_DEPTH_INFER_LITERAL;
 "SOURCE_DEPTH_INFER_ATOMIC",SOURCE_DEPTH_INFER_ATOMIC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT INFER ATOMS VERIFIED] %s\n%!" name)source_shift_infer_atoms_theorems;;
