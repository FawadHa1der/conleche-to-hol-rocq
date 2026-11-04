(* The installed source certificates imply every structural recurrence law. *)
open Con_leche;;
open Source_syntax;;
open Source_native;;
open Source_nat_pins;;
open Source_nat_equations;;
open Source_nat_invariant;;
open Source_nat_recurrence;;
open Source_nat_ground_context;;
let source_nat_law_tac op n k =
 DISCH_TAC THEN REPEAT GEN_TAC THEN
 SUBGOAL_THEN `source_natLitSupported env` ASSUME_TAC THENL
  [MP_TAC(ASSUME `source_natCertified S cval env`) THEN REWRITE_TAC[SOURCE_NAT_CERTIFIED] THEN
   DISCH_THEN(MP_TAC o SPECL [`phi:kname->num`;op]) THEN
   ASM_REWRITE_TAC[SOURCE_NAT_OP_NAMES; MEM] THEN MESON_TAC[SOURCE_NAT_GUARD_LITERAL]; ALL_TAC] THEN
 SUBGOAL_THEN `source_natValue S cval env phi natZeroName=source_natNumber S cval phi 0 /\
   (!m. st_app S (source_natValue S cval env phi natSuccName)(source_natNumber S cval phi m)=source_natNumber S cval phi(SUC m))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_VALUE_ZERO; SOURCE_NAT_VALUE_SUCC; SOURCE_NAT_OP1]; ALL_TAC] THEN
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;op;n;k] SOURCE_NAT_CERTIFIED_GROUND) THEN
 ASM_REWRITE_TAC[SOURCE_NAT_OP_NAMES; MEM] THEN
 REWRITE_TAC(SOURCE_NAT_EQUATIONS::LET_DEF::LET_END_DEF::SOURCE_NAT_AP1::SOURCE_NAT_AP2::ALL::
   SOURCE_READ_AT::SOURCE_CLOSEN::FST::SND::SOURCE_NAT_OP1::SOURCE_NAT_OP2::source_native_name_rewrites) THEN
 CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC[el 0(CONJUNCTS interp);el 4(CONJUNCTS interp);SOURCE_NAT_CONSTANT_READING;num_CONV `1`;vpush] THEN
 RULE_ASSUM_TAC(REWRITE_RULE source_native_name_rewrites) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];;
let SOURCE_NAT_CERTIFIED_LAWS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env ==>
   source_natRecurrenceLaws(st_app S)(source_natValue S cval env phi)(source_natNumber S cval phi)(source_natOpStored env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN REPEAT CONJ_TAC THENL
   [source_nat_law_tac `source_natPredName` `0` `0`;
    source_nat_law_tac `source_natPredName` `n:num` `0`;
    source_nat_law_tac `source_natAddName` `n:num` `0`;
    source_nat_law_tac `source_natAddName` `n:num` `k:num`;
    source_nat_law_tac `source_natSubName` `n:num` `0`;
    source_nat_law_tac `source_natSubName` `n:num` `k:num`;
    source_nat_law_tac `source_natMulName` `n:num` `0`;
    source_nat_law_tac `source_natMulName` `n:num` `k:num`;
    source_nat_law_tac `source_natPowName` `n:num` `0`;
    source_nat_law_tac `source_natPowName` `n:num` `k:num`;
    source_nat_law_tac `source_natBeqName` `0` `0`;
    source_nat_law_tac `source_natBeqName` `0` `k:num`;
    source_nat_law_tac `source_natBeqName` `n:num` `0`;
    source_nat_law_tac `source_natBeqName` `n:num` `k:num`;
    source_nat_law_tac `source_natBleName` `0` `k:num`;
    source_nat_law_tac `source_natBleName` `n:num` `0`;
    source_nat_law_tac `source_natBleName` `n:num` `k:num`]);;
let source_nat_equation_laws_theorems = ["SOURCE_NAT_CERTIFIED_LAWS",SOURCE_NAT_CERTIFIED_LAWS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT EQUATION LAWS VERIFIED] %s\n%!" name) source_nat_equation_laws_theorems;;
