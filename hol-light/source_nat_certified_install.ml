(* Every checked structural definition extends the recurrence invariant. *)
open Con_leche;;
open Recursor_transfer;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_native;;
open Source_nat_pins;;
open Source_nat_structural;;
open Source_nat_install_facts;;
open Source_nat_certificate_install;;
open Source_nat_growth;;
open Source_nat_invariant;;
let SOURCE_NAT_STORED_OTHER = prove
 (`!env ci c. ~(ci_name ci=c) ==>
   (source_natOpStored (MK_env(CONS ci(env_consts env))(env_tables env))c <=> source_natOpStored env c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_NAT_OP_STORED; ENV_FIND; env_consts; find_const]);;
let SOURCE_NAT_CERTIFIED_DEFINITION = prove
 (`!S cval env r cv value hint out. SetTheory S /\ GradedEnvModel S env cval /\
   (!phi. source_callsSound S cval env phi r) /\ source_natCertified S cval env /\
   source_checkDefnStructural r env cv value hint=INR out ==>
   source_natCertified S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r env cv=INR T /\ source_checkDefnVal r env cv value hint=INR out`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_DEFN_STRUCTURAL_RUN]; ALL_TAC] THEN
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
  REWRITE_TAC[SOURCE_NAT_CERTIFIED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `cv_name cv=c` THENL
   [SUBGOAL_THEN `source_natOpGuard out c /\ ALL(source_natOpStoredOk out)(source_natOpDeps c)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NAT_DEFINITION_CERTIFICATES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_NAT_HOLDS] THEN ASM_MESON_TAC[SOURCE_NAT_ACCEPTED_EQUATIONS];
    SUBGOAL_THEN `source_natOpStored env c` ASSUME_TAC THENL
     [MP_TAC(SPECL [`env:kenv`;`CIDefn cv value hint`;`c:kname`] SOURCE_NAT_STORED_OTHER) THEN
      ASM_REWRITE_TAC[ci_name; toConstantVal] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `source_natOpGuard env c /\ ALL(source_natOpStoredOk env)(source_natOpDeps c) /\ source_natHolds S cval env phi c`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_CERTIFIED]; ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_NAT_GUARD_GROWTH; SOURCE_NAT_DEPENDENCIES_GROWTH; SOURCE_NAT_HOLDS_GROWTH]]);;
let source_nat_certified_install_theorems = [
 "SOURCE_NAT_STORED_OTHER",SOURCE_NAT_STORED_OTHER;
 "SOURCE_NAT_CERTIFIED_DEFINITION",SOURCE_NAT_CERTIFIED_DEFINITION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT CERTIFIED INSTALL VERIFIED] %s\n%!" name) source_nat_certified_install_theorems;;
