(* Actual pushed hole values agree on all parameter and outer variables.
   The closed source mask is exactly the initial segment occupied by those
   values, including the empty-block case. *)
open Con_leche;;
open Source_identity_reduction;;
open Source_hole_frames;;
open Source_hole_spines;;
open Source_hole_closing;;
let SOURCE_AGREE_PREFIX_PUSH = prove
 (`!n rho rho' x y. source_agreeOff(\i. i<n)rho rho' ==>
   source_agreeOff(\i. i<SUC n)(vpush x rho)(vpush y rho')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_AGREE_OFF] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[LT_0;LT_SUC;vpush]);;
let SOURCE_CONS_VALUES_PREFIX = prove
 (`!xs ys n rho rho'. LENGTH xs=LENGTH ys /\ source_agreeOff(\i. i<n)rho rho' ==>
   source_agreeOff(\i. i<n+LENGTH xs)(source_consValues xs rho)(source_consValues ys rho')`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES;NOT_SUC;SUC_INJ;ADD_CLAUSES] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`a1:V list`;`SUC n`;`vpush h rho`;`vpush a0 rho'`]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_AGREE_PREFIX_PUSH THEN ASM_REWRITE_TAC[]);;
let SOURCE_CLOSED_HOLES_END = prove
 (`!d n j. source_closedHoles d n d j <=> j<d /\ n<=d-1-j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLOSED_HOLES] THEN
  SUBGOAL_THEN `j<d ==> d-1-j<d` ASSUME_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM LE_SUC_LT] THEN
    MP_TAC(SPECL[`d:num`;`j:num`] SOURCE_SUB_LAST_INDEX) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th->REWRITE_TAC[GSYM th]) THEN REWRITE_TAC[SOURCE_SUB_LE_SELF];
    ASM_MESON_TAC[]]);;
let SOURCE_LE_CLOSED_INDEX = prove
 (`!d n j. j<d ==> (n<=d-1-j <=> n+SUC j<=d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `d=(d-SUC j)+SUC j` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUB_ADD THEN ASM_REWRITE_TAC[LE_SUC_LT];ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)[ASSUME `d=(d-SUC j)+SUC j`] THEN
  REWRITE_TAC[LE_ADD_RCANCEL;SOURCE_SUB_ASSOC;ONE;ADD_CLAUSES]);;
let SOURCE_CLOSED_HOLES_PREFIX = prove
 (`!n k. source_closedHoles(n+k)n(n+k)=(\j. j<k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM;SOURCE_CLOSED_HOLES_END] THEN
  X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j<n+k` THENL
   [ASM_SIMP_TAC[SOURCE_LE_CLOSED_INDEX;LE_ADD_LCANCEL;LE_SUC_LT];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LTE_TRANS;LE_ADDR]]);;
let SOURCE_PUSHED_HOLES_AGREE = prove
 (`!n k xs ys rho. LENGTH xs=k /\ LENGTH ys=k ==>
   source_agreeOff(source_closedHoles(n+k)n(n+k))(source_consValues xs rho)(source_consValues ys rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CLOSED_HOLES_PREFIX] THEN
  MP_TAC(SPECL[`xs:V list`;`ys:V list`;`0`;`rho:num->V`;`rho:num->V`] SOURCE_CONS_VALUES_PREFIX) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;SOURCE_AGREE_OFF]);;
let source_hole_assignments_theorems = [
 "SOURCE_AGREE_PREFIX_PUSH",SOURCE_AGREE_PREFIX_PUSH;
 "SOURCE_CONS_VALUES_PREFIX",SOURCE_CONS_VALUES_PREFIX;
 "SOURCE_CLOSED_HOLES_END",SOURCE_CLOSED_HOLES_END;
 "SOURCE_LE_CLOSED_INDEX",SOURCE_LE_CLOSED_INDEX;
 "SOURCE_CLOSED_HOLES_PREFIX",SOURCE_CLOSED_HOLES_PREFIX;
 "SOURCE_PUSHED_HOLES_AGREE",SOURCE_PUSHED_HOLES_AGREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE ASSIGNMENTS VERIFIED] %s\n%!" name)source_hole_assignments_theorems;;
