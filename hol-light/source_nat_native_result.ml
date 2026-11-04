(* All source-native arithmetic results follow from accepted structural and
   WF certificates, including the source's optional power result. *)
open Con_leche;;
open Source_native;;
open Source_native_sound;;
open Source_nat_recurrence;;
open Source_nat_ground_context;;
open Source_nat_ground_result;;
open Source_nat_wf_ground_context;;
open Source_nat_wf_divmod;;
open Source_nat_wf_gcd;;
open Source_nat_wf_shift;;
open Source_nat_wf_bits;;
let SOURCE_NATIVE_BINARY_PARTITION = prove
 (`!c. MEM c source_natBinaryNames ==> MEM c source_natOpNames \/ MEM c source_natWfNames`,
  REWRITE_TAC[SOURCE_NAT_BINARY_NAMES;SOURCE_NAT_OP_NAMES;SOURCE_NAT_WF_NAMES;MEM] THEN MESON_TAC[]);;
let SOURCE_WF_CERTIFIED_RESULT = prove
 (`!S cval env phi rho c a b out. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ MEM c source_natWfNames /\ source_natOpStored env c /\ source_natOpResult c a b=SOME out ==>
   GradedDenoted S cval env out phi rho /\
   interp S cval env(EApp(EApp(EConst c [])(ELit(LitNat a)))(ELit(LitNat b)))phi rho=interp S cval env out phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natLitSupported env` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WF_GROUND_PINS];ALL_TAC] THEN
  SUBGOAL_THEN `!n. GradedDenoted S cval env(ELit(LitNat n))phi rho` ASSUME_TAC THENL
   [REWRITE_TAC[GradedDenoted;WellDenoted_lit] THEN ASM_MESON_TAC[SOURCE_NAT_SUPPORTED_WF];ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`] th) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [SOURCE_WF_DIV_VALUE;SOURCE_WF_MOD_VALUE;SOURCE_WF_GCD_VALUE;SOURCE_WF_SHIFTLEFT_VALUE;SOURCE_WF_SHIFTRIGHT_VALUE;
    SOURCE_WF_LAND_VALUE;SOURCE_WF_LOR_VALUE;SOURCE_WF_XOR_VALUE] THEN
  UNDISCH_TAC `MEM c source_natWfNames` THEN REWRITE_TAC[SOURCE_NAT_WF_NAMES;MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_OP_RESULT::SOURCE_NAT_OP1::SOURCE_NAT_OP2::source_native_name_rewrites)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[injectivity "option"]) THEN
  FIRST_X_ASSUM(fun th -> if snd(dest_eq(concl th))=`out:kexpr` then SUBST_ALL_TAC(SYM th) else failwith "not output equality") THEN
  REWRITE_TAC(el 4(CONJUNCTS interp)::SOURCE_NAT_CONSTANT_READING::SOURCE_NAT_LITERAL_READING::source_native_name_rewrites) THEN
  ASM_SIMP_TAC[]);;
let SOURCE_NATIVE_CERTIFIED_GROUND = prove
 (`!S cval env. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env ==>
   source_nativeGroundValues S cval env`,
  REWRITE_TAC[SOURCE_NATIVE_GROUND_VALUES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN SUBGOAL_THEN `MEM c source_natOpNames \/ MEM c source_natWfNames` DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_NATIVE_BINARY_PARTITION];
    ASM_MESON_TAC[SOURCE_NAT_CERTIFIED_RESULT];ASM_MESON_TAC[SOURCE_WF_CERTIFIED_RESULT]]);;
let source_nat_native_result_theorems = [
 "SOURCE_NATIVE_BINARY_PARTITION",SOURCE_NATIVE_BINARY_PARTITION;
 "SOURCE_WF_CERTIFIED_RESULT",SOURCE_WF_CERTIFIED_RESULT;
 "SOURCE_NATIVE_CERTIFIED_GROUND",SOURCE_NATIVE_CERTIFIED_GROUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT NATIVE RESULT VERIFIED] %s\n%!" name) source_nat_native_result_theorems;;
