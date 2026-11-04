(* Actual accepted shift certificates determine multiplication/division by
   powers of two; no recurrence law is assumed by these semantic results. *)
open Con_leche;;
open Source_native;;
open Source_nat_wf_gcd;;
open Source_nat_wf_divmod;;
open Source_nat_wf_ground_context;;
let SOURCE_WF_SHIFTLEFT_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natShiftLeftName ==>
   (!a b. ~(b=0) ==>
    source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftLeftName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftLeftName(source_natNumber S cval phi(2*a))(source_natNumber S cval phi(b-1))) /\
   (!a. source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftLeftName(source_natNumber S cval phi a)(source_natNumber S cval phi 0)=
    source_natNumber S cval phi a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN source_wf_numeric_tac `source_natShiftLeftName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_numeric_tac `source_natShiftLeftName` `a:num` `0`]);;
let SOURCE_WF_SHIFTRIGHT_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natShiftRightName ==>
   (!a b. ~(b=0) ==>
    source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftRightName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natOp2(st_app S)(source_natValue S cval env phi)natDivName
     (source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftRightName(source_natNumber S cval phi a)(source_natNumber S cval phi(b-1)))
     (source_natNumber S cval phi 2)) /\
   (!a. source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftRightName(source_natNumber S cval phi a)(source_natNumber S cval phi 0)=
    source_natNumber S cval phi a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN source_wf_numeric_tac `source_natShiftRightName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_numeric_tac `source_natShiftRightName` `a:num` `0`]);;
let SOURCE_WF_SHIFTLEFT_UNIQUE = prove
 (`!(op:num->num->V) (number:num->V). (!a. op a 0=number a) /\
   (!a b. ~(b=0) ==> op a b=op(2*a)(b-1)) ==> !a b. op a b=number(a*2 EXP b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `!b a. (op:num->num->V) a b=number(a*2 EXP b)` MP_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `a:num` THEN ASM_SIMP_TAC[NOT_SUC;SUC_SUB1;EXP;MULT_CLAUSES;MULT_AC];
    MESON_TAC[]]);;
let SOURCE_WF_SHIFTRIGHT_UNIQUE = prove
 (`!(op:num->num->V) (number:num->V) (divide:V->V->V).
   (!a. op a 0=number a) /\ (!a b. ~(b=0) ==> op a b=divide(op a(b-1))(number 2)) /\
   (!a. divide(number a)(number 2)=number(a DIV 2)) ==> !a b. op a b=number(a DIV 2 EXP b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `!b a. (op:num->num->V) a b=number(a DIV 2 EXP b)` MP_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `a:num` THEN ASM_SIMP_TAC[NOT_SUC;SUC_SUB1;EXP;DIV_1;DIV_DIV;MULT_SYM];
    MESON_TAC[]]);;
let SOURCE_WF_SHIFTLEFT_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_natOpStored env source_natShiftLeftName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftLeftName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(a*2 EXP b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\a b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftLeftName(source_natNumber S cval phi a)(source_natNumber S cval phi b)`;
    `source_natNumber S cval phi`] SOURCE_WF_SHIFTLEFT_UNIQUE) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_WF_SHIFTLEFT_STEPS]);;
let SOURCE_WF_SHIFTRIGHT_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_natOpStored env source_natShiftRightName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftRightName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(a DIV 2 EXP b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_natShiftRightName`] SOURCE_WF_GROUND_PINS) THEN
  ASM_REWRITE_TAC[SOURCE_NAT_WF_NAMES;MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natOpStored env natDivName` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_natOpStored env)(source_natOpDeps source_natShiftRightName)` THEN
    REWRITE_TAC(SOURCE_NAT_OP_DEPS::ALL::source_native_name_rewrites) THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\a b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natShiftRightName(source_natNumber S cval phi a)(source_natNumber S cval phi b)`;
    `source_natNumber S cval phi`;`source_natOp2(st_app S)(source_natValue S cval env phi)natDivName`] SOURCE_WF_SHIFTRIGHT_UNIQUE) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_WF_SHIFTRIGHT_STEPS;SOURCE_WF_DIV_VALUE]);;
let source_nat_wf_shift_theorems = [
 "SOURCE_WF_SHIFTLEFT_STEPS",SOURCE_WF_SHIFTLEFT_STEPS;
 "SOURCE_WF_SHIFTRIGHT_STEPS",SOURCE_WF_SHIFTRIGHT_STEPS;
 "SOURCE_WF_SHIFTLEFT_UNIQUE",SOURCE_WF_SHIFTLEFT_UNIQUE;
 "SOURCE_WF_SHIFTRIGHT_UNIQUE",SOURCE_WF_SHIFTRIGHT_UNIQUE;
 "SOURCE_WF_SHIFTLEFT_VALUE",SOURCE_WF_SHIFTLEFT_VALUE;
 "SOURCE_WF_SHIFTRIGHT_VALUE",SOURCE_WF_SHIFTRIGHT_VALUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF SHIFT VERIFIED] %s\n%!" name) source_nat_wf_shift_theorems;;
