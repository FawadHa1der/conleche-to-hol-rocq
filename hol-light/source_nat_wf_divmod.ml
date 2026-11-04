(* Strong induction identifies the actual accepted division/modulo readings
   with HOL's exact natural-number operations, including divisor zero. *)
open Con_leche;;
open Source_nat_wf_arithmetic;;
open Source_nat_wf_divmod_clauses;;
open Source_nat_ground_context;;
open Source_nat_wf_ground_context;;
let SOURCE_WF_DIV_UNIQUE = prove
 (`!(op:num->num->V) (number:num->V) (succ:V->V).
   (!a. op a 0=number 0) /\ (!a b. a<b ==> op a b=number 0) /\
   (!a b. ~(b=0) /\ b<=a ==> op a b=succ(op(a-b)b)) /\ (!n. succ(number n)=number(SUC n)) ==>
   !a b. op a b=number(a DIV b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN X_GEN_TAC `b:num` THEN
  ASM_CASES_TAC `b=0` THEN ASM_REWRITE_TAC[DIV_ZERO] THEN ASM_CASES_TAC `b<=a` THENL
   [SUBGOAL_THEN `a-b<a` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_SUB_DECREASES]; ALL_TAC] THEN
    SUBGOAL_THEN `(op:num->num->V)(a-b)b=number((a-b) DIV b)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_NAT_DIV_SUB_STEP];
    SUBGOAL_THEN `a<b` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LE]; ASM_SIMP_TAC[DIV_LT]]]);;
let SOURCE_WF_MOD_UNIQUE = prove
 (`!(op:num->num->V) (number:num->V).
   (!a. op a 0=number a) /\ (!a b. a<b ==> op a b=number a) /\
   (!a b. ~(b=0) /\ b<=a ==> op a b=op(a-b)b) ==>
   !a b. op a b=number(a MOD b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN X_GEN_TAC `b:num` THEN
  ASM_CASES_TAC `b=0` THEN ASM_REWRITE_TAC[MOD_ZERO] THEN ASM_CASES_TAC `b<=a` THENL
   [SUBGOAL_THEN `a-b<a` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_SUB_DECREASES]; ALL_TAC] THEN
    SUBGOAL_THEN `(op:num->num->V)(a-b)b=number((a-b) MOD b)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_NAT_MOD_SUB_STEP];
    SUBGOAL_THEN `a<b` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LE]; ASM_SIMP_TAC[MOD_LT]]]);;
let SOURCE_WF_DIV_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_natOpStored env natDivName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)natDivName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(a DIV b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\a b. source_natOp2(st_app S)(source_natValue S cval env phi)natDivName(source_natNumber S cval phi a)(source_natNumber S cval phi b)`;
    `source_natNumber S cval phi`;`source_natOp1(st_app S)(source_natValue S cval env phi)natSuccName`] SOURCE_WF_DIV_UNIQUE) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `source_natLitSupported env` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`natDivName`] SOURCE_WF_GROUND_PINS) THEN
    ASM_REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_WF_DIV_STEPS; SOURCE_NAT_VALUE_SUCC]]);;
let SOURCE_WF_MOD_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_natOpStored env natModName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)natModName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(a MOD b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\a b. source_natOp2(st_app S)(source_natValue S cval env phi)natModName(source_natNumber S cval phi a)(source_natNumber S cval phi b)`;
    `source_natNumber S cval phi`] SOURCE_WF_MOD_UNIQUE) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_WF_MOD_STEPS]);;
let source_nat_wf_divmod_theorems = [
 "SOURCE_WF_DIV_UNIQUE",SOURCE_WF_DIV_UNIQUE;
 "SOURCE_WF_MOD_UNIQUE",SOURCE_WF_MOD_UNIQUE;
 "SOURCE_WF_DIV_VALUE",SOURCE_WF_DIV_VALUE;
 "SOURCE_WF_MOD_VALUE",SOURCE_WF_MOD_VALUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF DIVMOD VERIFIED] %s\n%!" name) source_nat_wf_divmod_theorems;;
