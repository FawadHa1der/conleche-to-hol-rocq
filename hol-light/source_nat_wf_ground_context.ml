(* Instantiate retained WF clauses at actual numeral values, with the Nat
   context justified by the installed guards and graded model. *)
open Con_leche;;
open Graded_kernel;;
open Source_native;;
open Source_native_sound;;
open Source_nat_pins;;
open Source_nat_ground_context;;
open Source_nat_ground_result;;
open Source_nat_wf_invariant;;
open Source_nat_wf_value_clauses;;
let SOURCE_WF_GROUND_PINS = prove
 (`!S cval env c. source_wfCertified S cval env /\ MEM c source_natWfNames /\ source_natOpStored env c ==>
   source_natLitSupported env /\ ALL(source_natOpStored env)(source_natOpDeps c)`,
  MESON_TAC[SOURCE_WF_CERTIFIED_PINS; SOURCE_NAT_GUARD_LITERAL; SOURCE_NAT_DEPENDENCIES_STORED]);;
let SOURCE_WF_GROUND_CLAUSE = prove
 (`!S cval env phi c n k st. SetTheory S /\ GradedEnvModel S env cval /\ source_wfCertified S cval env /\
   MEM c source_natWfNames /\ source_natOpStored env c /\ MEM st(source_divModCertStmts c) /\
   ALL(source_wfValueEquation S cval env phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S))))(FST st) ==>
   source_wfValueEquation S cval env phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))(SND st)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_divModEnvGuard env c /\ source_wfHolds S cval env phi st` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_CERTIFIED; GSYM ALL_MEM]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_WF_VALUE_CLAUSE THEN EXISTS_TAC `c:kname` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NAT_GROUND_CONTEXT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_WF_GROUND_PINS]);;
let SOURCE_WF_GROUND_ONE = prove
 (`!S cval env phi c n k h target. SetTheory S /\ GradedEnvModel S env cval /\ source_wfCertified S cval env /\
   MEM c source_natWfNames /\ source_natOpStored env c /\ MEM([h],target)(source_divModCertStmts c) /\
   source_wfValueEquation S cval env phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))h ==>
   source_wfValueEquation S cval env phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`c:kname`;`n:num`;`k:num`;
    `([h],target):kexpr list#kexpr`] SOURCE_WF_GROUND_CLAUSE) THEN ASM_REWRITE_TAC[FST; SND; ALL]);;
let SOURCE_WF_GROUND_TWO = prove
 (`!S cval env phi c n k h1 h2 target. SetTheory S /\ GradedEnvModel S env cval /\ source_wfCertified S cval env /\
   MEM c source_natWfNames /\ source_natOpStored env c /\ MEM([h1;h2],target)(source_divModCertStmts c) /\
   source_wfValueEquation S cval env phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))h1 /\
   source_wfValueEquation S cval env phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))h2 ==>
   source_wfValueEquation S cval env phi
    (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`c:kname`;`n:num`;`k:num`;
    `([h1;h2],target):kexpr list#kexpr`] SOURCE_WF_GROUND_CLAUSE) THEN ASM_REWRITE_TAC[FST; SND; ALL]);;
let source_nat_wf_ground_context_theorems = [
 "SOURCE_WF_GROUND_PINS",SOURCE_WF_GROUND_PINS;
 "SOURCE_WF_GROUND_CLAUSE",SOURCE_WF_GROUND_CLAUSE;
 "SOURCE_WF_GROUND_ONE",SOURCE_WF_GROUND_ONE;
 "SOURCE_WF_GROUND_TWO",SOURCE_WF_GROUND_TWO];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF GROUND CONTEXT VERIFIED] %s\n%!" name) source_nat_wf_ground_context_theorems;;
