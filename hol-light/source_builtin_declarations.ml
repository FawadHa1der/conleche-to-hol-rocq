(* Accepted ordinary and pinned declaration arms preserve the concrete
   primitive recursor models. General inductive blocks remain separate. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_nat_definition_stage;;
open Source_trust_stage;;
open Source_axiom_stage;;
open Source_axiom_model;;
open Source_inductive_stage;;
open Source_builtin_transfer;;
open Source_basis_recursors;;
let SOURCE_BUILTIN_DEFN = prove
 (`!S cval env r cv value hint out. source_builtinRecursors S cval env /\
   source_checkConstantVal r env cv=INR T /\ source_checkDefnVal r env cv value hint=INR out ==>
   source_builtinRecursors S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BUILTIN_RECURSORS_ORDINARY;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_BUILTIN_DEFN_NATIVE = prove
 (`!S cval env r pins cv value hint out. source_builtinRecursors S cval env /\
   source_checkDefnNative r pins env cv value hint=INR out ==>
   source_builtinRecursors S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  MESON_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN;SOURCE_BUILTIN_DEFN]);;
let SOURCE_BUILTIN_OPAQUE = prove
 (`!S cval env r cv value out. source_builtinRecursors S cval env /\ source_checkOpaqueStage r env cv value=INR out ==>
   source_builtinRecursors S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN;SOURCE_CHECK_OPAQUE_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BUILTIN_RECURSORS_ORDINARY;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_BUILTIN_THEOREM = prove
 (`!S cval env r cv value out. source_builtinRecursors S cval env /\
   source_checkConstantVal r env cv=INR T /\ source_checkThmVal r env cv value=INR out ==>
   source_builtinRecursors S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BUILTIN_RECURSORS_ORDINARY;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_BUILTIN_AXIOM = prove
 (`!S cval env r cv out. source_builtinRecursors S cval env /\ source_checkAxiomStage r env cv=INR out ==>
   source_builtinRecursors S(source_axiomStageReading S cval env cv)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_RUN];
    SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `!w:(kname->num)->V. source_builtinRecursors S(extend_cval(cv_name cv)w cval)
      (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_BUILTIN_RECURSORS_ORDINARY];ALL_TAC] THEN
    MP_TAC(SPECL[`env:kenv`;`cv:constant_val`;`out:kenv`]SOURCE_CHECK_AXIOM_AFTER_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[]]);;
let SOURCE_BUILTIN_QUOTIENT = prove
 (`!S cval env kind cv out. SetTheory S /\ source_builtinRecursors S cval env /\ source_checkQuotient env kind cv=INR out ==>
   source_builtinRecursors S(source_quotientReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN;SOURCE_QUOTIENT_READING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BUILTIN_RECURSORS_BASIS]);;
let SOURCE_BUILTIN_PINNED_INDUCTIVE = prove
 (`!S cval env kind checkBlock r block np out. SetTheory S /\ source_builtinRecursors S cval env /\ source_basisPinHit block=SOME kind /\
   source_checkInductiveWith checkBlock r env block np=INR out ==>
   source_builtinRecursors S(source_basisReading kind S cval)out`,
  MESON_TAC[SOURCE_INDUCTIVE_BASIS_FIRST;SOURCE_BUILTIN_RECURSORS_BASIS]);;
let source_builtin_declarations_theorems = [
 "SOURCE_BUILTIN_DEFN",SOURCE_BUILTIN_DEFN;
 "SOURCE_BUILTIN_DEFN_NATIVE",SOURCE_BUILTIN_DEFN_NATIVE;
 "SOURCE_BUILTIN_OPAQUE",SOURCE_BUILTIN_OPAQUE;
 "SOURCE_BUILTIN_THEOREM",SOURCE_BUILTIN_THEOREM;
 "SOURCE_BUILTIN_AXIOM",SOURCE_BUILTIN_AXIOM;
 "SOURCE_BUILTIN_QUOTIENT",SOURCE_BUILTIN_QUOTIENT;
 "SOURCE_BUILTIN_PINNED_INDUCTIVE",SOURCE_BUILTIN_PINNED_INDUCTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN DECLARATIONS VERIFIED] %s\n%!" name)source_builtin_declarations_theorems;;
