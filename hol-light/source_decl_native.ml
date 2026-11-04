(* The concrete axiom/quotient/basis-pinned and value declaration arms retain
   both families of accepted native certificates. *)
open Con_leche;;
open Source_inference;;
open Source_axiom_stage;;
open Source_axiom_model;;
open Source_quotient_stage;;
open Source_inductive_stage;;
open Source_nat_retained;;
open Source_nat_wf_retained;;
open Source_nat_wf_certified_install;;
open Source_basis_native;;
let SOURCE_AXIOM_STAGE_NATIVE = prove
 (`!S cval env r cv out. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkAxiomStage r env cv=INR out ==>
   source_natCertified S(source_axiomStageReading S cval env cv)out /\ source_wfCertified S(source_axiomStageReading S cval env cv)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_RUN];
    SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `!w:(kname->num)->V.
      source_natCertified S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) /\
      source_wfCertified S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))` ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`w:(kname->num)->V`] SOURCE_NAT_CERTIFIED_FRESH_NONDEF);
        MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`w:(kname->num)->V`] SOURCE_WF_CERTIFIED_FRESH_NONDEF)] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;const_value];ALL_TAC] THEN
    MP_TAC(SPECL [`env:kenv`;`cv:constant_val`;`out:kenv`] SOURCE_CHECK_AXIOM_AFTER_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[]]);;
let SOURCE_QUOTIENT_NATIVE = prove
 (`!S cval env kind cv out. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkQuotient env kind cv=INR out ==>
   source_natCertified S(source_quotientReading kind S cval)out /\ source_wfCertified S(source_quotientReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN;SOURCE_QUOTIENT_READING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_PRESERVES_NATIVE]);;
let SOURCE_PINNED_INDUCTIVE_NATIVE = prove
 (`!S cval env kind checkBlock r block np out. SetTheory S /\ GradedEnvModel S env cval /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\ source_basisPinHit block=SOME kind /\
   source_checkInductiveWith checkBlock r env block np=INR out ==>
   source_natCertified S(source_basisReading kind S cval)out /\ source_wfCertified S(source_basisReading kind S cval)out`,
  MESON_TAC[SOURCE_INDUCTIVE_BASIS_FIRST;SOURCE_BASIS_PRESERVES_NATIVE]);;
let SOURCE_OPAQUE_STAGE_NATIVE = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkOpaqueStage r env cv value=INR out ==>
   source_natCertified S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out /\
   source_wfCertified S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN;SOURCE_NAT_CERTIFIED_OPAQUE;SOURCE_WF_CERTIFIED_OPAQUE]);;
let SOURCE_THEOREM_STAGE_NATIVE = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkConstantVal r env cv=INR T /\ source_checkThmVal r env cv value=INR out ==>
   source_natCertified S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out /\
   source_wfCertified S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  MESON_TAC[SOURCE_NAT_CERTIFIED_THEOREM;SOURCE_WF_CERTIFIED_THEOREM]);;
let source_decl_native_theorems = [
 "SOURCE_AXIOM_STAGE_NATIVE",SOURCE_AXIOM_STAGE_NATIVE;
 "SOURCE_QUOTIENT_NATIVE",SOURCE_QUOTIENT_NATIVE;
 "SOURCE_PINNED_INDUCTIVE_NATIVE",SOURCE_PINNED_INDUCTIVE_NATIVE;
 "SOURCE_OPAQUE_STAGE_NATIVE",SOURCE_OPAQUE_STAGE_NATIVE;
 "SOURCE_THEOREM_STAGE_NATIVE",SOURCE_THEOREM_STAGE_NATIVE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE DECL NATIVE VERIFIED] %s\n%!" name) source_decl_native_theorems;;
