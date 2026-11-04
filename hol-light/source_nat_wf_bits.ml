(* The three actual bitwise WF clauses determine the native evaluator at
   every pair of numeral arguments. Dependencies follow from stored pins. *)
open Con_leche;;
open Source_native;;
open Source_nat_arithmetic;;
open Source_nat_bit_recurrence;;
open Source_nat_wf_gcd;;
open Source_nat_wf_structural_values;;
open Source_nat_wf_ground_context;;
let SOURCE_WF_LAND_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natLandName ==>
   (!a b. ~(a=0) ==> source_natOp2(st_app S)(source_natValue S cval env phi)source_natLandName(source_natNumber S cval phi(a))(source_natNumber S cval phi(b))=
     source_natOp2(st_app S)(source_natValue S cval env phi)source_natAddName(source_natOp2(st_app S)(source_natValue S cval env phi)source_natMulName(source_natNumber S cval phi(2))(source_natOp2(st_app S)(source_natValue S cval env phi)source_natLandName(source_natNumber S cval phi(a DIV 2))(source_natNumber S cval phi(b DIV 2))))(source_natNumber S cval phi((a MOD 2)*(b MOD 2)))) /\
   (!b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natLandName(source_natNumber S cval phi(0))(source_natNumber S cval phi(b))=source_natNumber S cval phi(0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN source_wf_numeric_tac `source_natLandName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_numeric_tac `source_natLandName` `0` `b:num`]);;
let SOURCE_WF_LOR_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natLorName ==>
   (!a b. ~(a=0) ==> source_natOp2(st_app S)(source_natValue S cval env phi)source_natLorName(source_natNumber S cval phi(a))(source_natNumber S cval phi(b))=
     source_natOp2(st_app S)(source_natValue S cval env phi)source_natAddName(source_natOp2(st_app S)(source_natValue S cval env phi)source_natMulName(source_natNumber S cval phi(2))(source_natOp2(st_app S)(source_natValue S cval env phi)source_natLorName(source_natNumber S cval phi(a DIV 2))(source_natNumber S cval phi(b DIV 2))))(source_natNumber S cval phi((a MOD 2+b MOD 2)-(a MOD 2)*(b MOD 2)))) /\
   (!b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natLorName(source_natNumber S cval phi(0))(source_natNumber S cval phi(b))=source_natNumber S cval phi(b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN source_wf_numeric_tac `source_natLorName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_numeric_tac `source_natLorName` `0` `b:num`]);;
let SOURCE_WF_XOR_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natXorName ==>
   (!a b. ~(a=0) ==> source_natOp2(st_app S)(source_natValue S cval env phi)source_natXorName(source_natNumber S cval phi(a))(source_natNumber S cval phi(b))=
     source_natOp2(st_app S)(source_natValue S cval env phi)source_natAddName(source_natOp2(st_app S)(source_natValue S cval env phi)source_natMulName(source_natNumber S cval phi(2))(source_natOp2(st_app S)(source_natValue S cval env phi)source_natXorName(source_natNumber S cval phi(a DIV 2))(source_natNumber S cval phi(b DIV 2))))(source_natNumber S cval phi((a MOD 2+b MOD 2) MOD 2))) /\
   (!b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natXorName(source_natNumber S cval phi(0))(source_natNumber S cval phi(b))=source_natNumber S cval phi(b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN source_wf_numeric_tac `source_natXorName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_numeric_tac `source_natXorName` `0` `b:num`]);;
let source_wf_bits_value_tac c f steps recurrence =
 REPEAT GEN_TAC THEN STRIP_TAC THEN
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;c] SOURCE_WF_GROUND_PINS) THEN
 ASM_REWRITE_TAC[SOURCE_NAT_WF_NAMES;MEM] THEN STRIP_TAC THEN
 SUBGOAL_THEN `source_natOpStored env source_natAddName /\ source_natOpStored env source_natMulName` STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC (mk_comb(mk_comb(`ALL:(kname->bool)->kname list->bool`,`source_natOpStored env`),mk_comb(`source_natOpDeps`,c))) THEN
   REWRITE_TAC(SOURCE_NAT_OP_DEPS::ALL::source_native_name_rewrites) THEN MESON_TAC[]; ALL_TAC] THEN
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`] steps) THEN
 ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN X_GEN_TAC `b:num` THEN
 ASM_CASES_TAC `a=0` THEN ASM_REWRITE_TAC[SOURCE_NAT_BITS_ZERO_LEFT] THEN
 SUBGOAL_THEN `a DIV 2<a` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_HALF_LT_POS]; ALL_TAC] THEN
 SUBGOAL_THEN (subst [c,`c:kname`;f,`f:num->num->num`]
   `source_natOp2(st_app S)(source_natValue S cval env phi)c(source_natNumber S cval phi(a DIV 2))(source_natNumber S cval phi(b DIV 2))=
    source_natNumber S cval phi(f(a DIV 2)(b DIV 2))`) ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
 ASM_SIMP_TAC[SOURCE_WF_VALUE_ADD;SOURCE_WF_VALUE_MUL;GSYM recurrence];;
let SOURCE_WF_LAND_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natLandName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natLandName(source_natNumber S cval phi(a))(source_natNumber S cval phi(b))=source_natNumber S cval phi(source_natLand a b)`,
  source_wf_bits_value_tac `source_natLandName` `source_natLand` SOURCE_WF_LAND_STEPS SOURCE_NAT_LAND_RECURRENCE);;
let SOURCE_WF_LOR_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natLorName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natLorName(source_natNumber S cval phi(a))(source_natNumber S cval phi(b))=source_natNumber S cval phi(source_natLor a b)`,
  source_wf_bits_value_tac `source_natLorName` `source_natLor` SOURCE_WF_LOR_STEPS SOURCE_NAT_LOR_RECURRENCE);;
let SOURCE_WF_XOR_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natXorName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natXorName(source_natNumber S cval phi(a))(source_natNumber S cval phi(b))=source_natNumber S cval phi(source_natLxor a b)`,
  source_wf_bits_value_tac `source_natXorName` `source_natLxor` SOURCE_WF_XOR_STEPS SOURCE_NAT_LXOR_RECURRENCE);;
let source_nat_wf_bits_theorems = [
 "SOURCE_WF_LAND_STEPS",SOURCE_WF_LAND_STEPS;
 "SOURCE_WF_LOR_STEPS",SOURCE_WF_LOR_STEPS;
 "SOURCE_WF_XOR_STEPS",SOURCE_WF_XOR_STEPS;
 "SOURCE_WF_LAND_VALUE",SOURCE_WF_LAND_VALUE;
 "SOURCE_WF_LOR_VALUE",SOURCE_WF_LOR_VALUE;
 "SOURCE_WF_XOR_VALUE",SOURCE_WF_XOR_VALUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF BITS VERIFIED] %s\n%!" name) source_nat_wf_bits_theorems;;
