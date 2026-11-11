(* Missing annotated free-variable slots and their shift characterization.
   The unary transport lemma uses only syntactic equivariance and frames. *)
open Con_leche;;
open Source_syntax;;
open Source_depth_shift;;
open Source_depth_frames;;
open Source_offset_sound;;
let SOURCE_DEPTH_GAP = new_recursive_definition expr_RECURSION
 `(!p i. source_depthGap p(EBVar i) <=> T) /\
  (!p i ty. source_depthGap p(EFVar i ty) <=> ~(i=p) /\ source_depthGap p ty) /\
  (!p u. source_depthGap p(ESort u) <=> T) /\ (!p n us. source_depthGap p(EConst n us) <=> T) /\
  (!p a b. source_depthGap p(EApp a b) <=> source_depthGap p a /\ source_depthGap p b) /\
  (!p a b. source_depthGap p(ELam a b) <=> source_depthGap p a /\ source_depthGap p b) /\
  (!p a b. source_depthGap p(EForall a b) <=> source_depthGap p a /\ source_depthGap p b) /\
  (!p a b c. source_depthGap p(ELet a b c) <=> source_depthGap p a /\ source_depthGap p b /\ source_depthGap p c) /\
  (!p l. source_depthGap p(ELit l) <=> T) /\ (!p n i e. source_depthGap p(EProj n i e) <=> source_depthGap p e)`;;
let SOURCE_DEPTH_GAP_LEAVES = prove
 (`!e p. source_depthGap p e <=> !i ty. MEM(i,ty)(source_fvarLeaves e) ==> ~(i=p)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_GAP;SOURCE_FVARLEAVES;MEM;MEM_APPEND;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_DEPTH_GAP_SCOPED = prove
 (`!e p d. source_wscoped d e /\ d<=p ==> source_depthGap p e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEPTH_GAP_LEAVES] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_LEAF_SCOPED;LTE_TRANS;LT_REFL]);;
let source_depth_gap_arithmetic = prove
 (`!p i. p<i ==> p<=PRE i /\ SUC(PRE i)=i`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT_SUC_LE;PRE;LT] THEN MESON_TAC[LT_IMP_LE;LE_REFL]);;
let SOURCE_DEPTH_GAP_INVERSE = prove
 (`!e p. source_depthGap p e ==> source_depthShift p(source_depthUnshift p e)=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_GAP;SOURCE_DEPTH_UNSHIFT;SOURCE_DEPTH_SHIFT] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT;source_depth_gap_arithmetic]) THEN ASM_SIMP_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  TRY(MP_TAC(SPECL[`p:num`;`a0:num`] source_depth_gap_arithmetic) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[NOT_LT;LE_ANTISYM]);;
let SOURCE_DEPTH_SHIFT_GAP = prove
 (`!e p d. source_wscoped d e ==> source_depthGap p(source_depthShift p e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_WSCOPED;SOURCE_DEPTH_GAP] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_GAP]) THEN
  ASM_MESON_TAC[SOURCE_DEPTH_GAP_SCOPED;NOT_LE;LT_IMP_LE;LT_SUC_LE;LT_REFL]);;
let SOURCE_DEPTH_UNSHIFT_FRAME = prove
 (`!e p d. p<=d /\ source_depthGap p e /\ source_frame(SUC d)e ==>
   source_frame d(source_depthUnshift p e)`,
  MESON_TAC[SOURCE_DEPTH_SHIFT_FRAME;SOURCE_DEPTH_GAP_INVERSE]);;
let SOURCE_DEPTH_MAP = new_recursive_definition sum_RECURSION
 `(!f:A->B. !err:source_error. source_depthMap f(INL err)=INL err) /\
  (!f:A->B. !v. source_depthMap f(INR v)=INR(f v))`;;
let SOURCE_DEPTH_MAP_SUCCESS = prove
 (`!f:A->B. !a out. source_depthMap f a=INR out <=> ?v. a=INR v /\ out=f v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;distinctness "sum";injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_DEPTH_GAP_UNARY = prove
 (`!f:num->kexpr->source_error+kexpr.
   (!p d e. p<=d /\ source_frame d e ==>
    f(SUC d)(source_depthShift p e)=source_depthMap(source_depthShift p)(f d e)) /\
   (!d e out. source_frame d e /\ f d e=INR out ==> source_frame d out) ==>
   !p d e out. p<=d /\ source_depthGap p e /\ source_frame(SUC d)e /\ f(SUC d)e=INR out ==>
    source_depthGap p out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_depthUnshift p e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEPTH_UNSHIFT_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_depthMap(source_depthShift p)((f:num->kexpr->source_error+kexpr)d(source_depthUnshift p e))=INR out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEPTH_GAP_INVERSE];ALL_TAC] THEN
  UNDISCH_TAC `source_depthMap(source_depthShift p)((f:num->kexpr->source_error+kexpr)d(source_depthUnshift p e))=INR out` THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP_SUCCESS] THEN DISCH_THEN(X_CHOOSE_THEN `v:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_frame d v` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_GAP THEN EXISTS_TAC `d:num` THEN ASM_MESON_TAC[SOURCE_FRAME]);;
let source_depth_gap_theorems = [
 "SOURCE_DEPTH_GAP_LEAVES",SOURCE_DEPTH_GAP_LEAVES;
 "SOURCE_DEPTH_GAP_SCOPED",SOURCE_DEPTH_GAP_SCOPED;
 "SOURCE_DEPTH_GAP_INVERSE",SOURCE_DEPTH_GAP_INVERSE;
 "SOURCE_DEPTH_SHIFT_GAP",SOURCE_DEPTH_SHIFT_GAP;
 "SOURCE_DEPTH_UNSHIFT_FRAME",SOURCE_DEPTH_UNSHIFT_FRAME;
 "SOURCE_DEPTH_MAP_SUCCESS",SOURCE_DEPTH_MAP_SUCCESS;
 "SOURCE_DEPTH_GAP_UNARY",SOURCE_DEPTH_GAP_UNARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE DEPTH GAP VERIFIED] %s\n%!" name)source_depth_gap_theorems;;
