(* The bounded lambda comparison loop, retaining its exact body/type checks. *)
open Con_leche;;
open Source_lambda;;
open Source_shift_opened;;
let SOURCE_LAMS_NEXT = new_definition
 `source_lamsNext mode r env fuel d b1 b2=match b1,b2 with
   ELam C1 c1,ELam C2 c2 -> if b1=b2 then INR T else source_defeqLams mode r env fuel(SUC d)C1 c1 C2 c2
   | _ -> source_defeqLamsInner mode r env d b1 b2`;;
let SOURCE_LAMS_PREFIX_ZERO = prove
 (`!mode r env d A1 B1 A2 B2. source_defeqLams mode r env 0 d A1 B1 A2 B2=
   source_openedCompare r env d(source_defeqLamsInner mode r env d)A1 B1 A2 B2`,
  REWRITE_TAC[SOURCE_DEFEQ_LAMS;SOURCE_OPENED_COMPARE]);;
let SOURCE_LAMS_PREFIX_SUC = prove
 (`!fuel mode r env d A1 B1 A2 B2. source_defeqLams mode r env(SUC fuel)d A1 B1 A2 B2=
   source_openedCompare r env d(source_lamsNext mode r env fuel d)A1 B1 A2 B2`,
  REWRITE_TAC[SOURCE_DEFEQ_LAMS;SOURCE_OPENED_COMPARE;SOURCE_LAMS_NEXT;LET_DEF;LET_END_DEF]);;
let SOURCE_DEPTH_LAMS_NEXT = prove
 (`!env r mode fuel p d b1 b2. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame(SUC d)b1 /\ source_frame(SUC d)b2 /\
   (!p d A1 B1 A2 B2. p<=d /\ source_frame d(ELam A1 B1) /\ source_frame d(ELam A2 B2) ==>
    source_defeqLams mode r env fuel(SUC d)(source_depthShift p A1)(source_depthShift p B1)(source_depthShift p A2)(source_depthShift p B2)=
    source_defeqLams mode r env fuel d A1 B1 A2 B2) ==>
   source_lamsNext mode r env fuel(SUC d)(source_depthShift p b1)(source_depthShift p b2)=source_lamsNext mode r env fuel d b1 b2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`r:source_calls`;`mode:source_mode`;`p:num`;`d:num`;`b1:kexpr`;`b2:kexpr`]SOURCE_DEPTH_LAMS_INNER) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_frame(SUC d)b1` THEN UNDISCH_TAC `source_frame(SUC d)b2` THEN
  STRUCT_CASES_TAC(ISPEC `b1:kexpr`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `b2:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_LAMS_NEXT;SOURCE_DEPTH_SHIFT] THEN
  REPEAT STRIP_TAC THEN
  TRY(REPEAT(COND_CASES_TAC THEN POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)) THEN
   ASM_REWRITE_TAC[SOURCE_LAMS_NEXT] THEN NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(ELam(source_depthShift p a0)(source_depthShift p a1)=ELam(source_depthShift p a0')(source_depthShift p a1')) <=>
    (ELam a0 a1=ELam a0' a1')` SUBST1_TAC THENL
   [REWRITE_TAC[injectivity "kexpr";SOURCE_DEPTH_SHIFT_INJECTIVE];ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE;LE_TRANS]);;
let SOURCE_DEPTH_LAMBDAS = prove
 (`!fuel env r mode p d A1 B1 A2 B2. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame d(ELam A1 B1) /\ source_frame d(ELam A2 B2) ==>
   source_defeqLams mode r env fuel(SUC d)(source_depthShift p A1)(source_depthShift p B1)(source_depthShift p A2)(source_depthShift p B2)=
   source_defeqLams mode r env fuel d A1 B1 A2 B2`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[SOURCE_LAMS_PREFIX_ZERO] THEN MATCH_MP_TAC SOURCE_DEPTH_OPENED_COMPARE THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_DEPTH_LAMS_INNER];
    REWRITE_TAC[SOURCE_LAMS_PREFIX_SUC] THEN MATCH_MP_TAC SOURCE_DEPTH_OPENED_COMPARE THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_LAMS_NEXT THEN ASM_MESON_TAC[]]);;
let source_shift_lambdas_theorems = [
 "SOURCE_LAMS_PREFIX_ZERO",SOURCE_LAMS_PREFIX_ZERO;
 "SOURCE_LAMS_PREFIX_SUC",SOURCE_LAMS_PREFIX_SUC;
 "SOURCE_DEPTH_LAMS_NEXT",SOURCE_DEPTH_LAMS_NEXT;
 "SOURCE_DEPTH_LAMBDAS",SOURCE_DEPTH_LAMBDAS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT LAMBDAS VERIFIED] %s\n%!" name)source_shift_lambdas_theorems;;
