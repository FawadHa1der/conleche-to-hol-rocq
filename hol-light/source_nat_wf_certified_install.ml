(* Successful source definition insertion retains every previous WF clause
   and establishes the exact new operation's checked clauses. *)
open Con_leche;;
open Recursor_transfer;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_nat_growth;;
open Source_nat_certified_install;;
open Source_nat_definition_stage;;
open Source_nat_wf_accepted;;
open Source_nat_wf_invariant;;
let SOURCE_WF_CERTIFIED_DEFINITION = prove
 (`!S cval env r pins cv value hint out. SetTheory S /\ GradedEnvModel S env cval /\
   (!phi. source_callsSound S cval env phi r) /\ source_wfCertified S cval env /\
   source_checkDefnNative r pins env cv value hint=INR out ==>
   source_wfCertified S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r env cv=INR T /\ source_checkDefnVal r env cv value hint=INR out`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN; SOURCE_DEFN_STRUCTURAL_RUN]; ALL_TAC] THEN
  SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_DEFN_RUN]; ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]; ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth env out /\
    GradedTransfer S cval env (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[ci_name; toConstantVal];
      MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
        `source_valueReading S cval env value`] GRADED_TRANSFER_FRESH) THEN ASM_REWRITE_TAC[ci_name; toConstantVal]]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_WF_CERTIFIED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `cv_name cv=c` THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_WF_PINS; SOURCE_WF_ACCEPTED_CLAUSES];
    SUBGOAL_THEN `source_natOpStored env c` ASSUME_TAC THENL
     [MP_TAC(SPECL [`env:kenv`;`CIDefn cv value hint`;`c:kname`] SOURCE_NAT_STORED_OTHER) THEN
      ASM_REWRITE_TAC[ci_name; toConstantVal] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `source_divModEnvGuard env c /\ ALL(source_wfHolds S cval env phi)(source_divModCertStmts c)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WF_CERTIFIED]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_WF_GUARD_GROWTH];
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_WF_HOLDS_GROWTH; GSYM ALL_MEM]]]);;
let SOURCE_NATIVE_CERTIFIED_DEFINITION = prove
 (`!S cval env r pins cv value hint out. SetTheory S /\ GradedEnvModel S env cval /\
   (!phi. source_callsSound S cval env phi r) /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkDefnNative r pins env cv value hint=INR out ==>
   source_natCertified S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out /\
   source_wfCertified S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  MESON_TAC[SOURCE_NAT_CERTIFIED_DEFINITION; SOURCE_WF_CERTIFIED_DEFINITION; SOURCE_DEFN_NATIVE_RUN]);;
let source_nat_wf_certified_install_theorems = [
 "SOURCE_WF_CERTIFIED_DEFINITION",SOURCE_WF_CERTIFIED_DEFINITION;
 "SOURCE_NATIVE_CERTIFIED_DEFINITION",SOURCE_NATIVE_CERTIFIED_DEFINITION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF CERTIFIED INSTALL VERIFIED] %s\n%!" name) source_nat_wf_certified_install_theorems;;
