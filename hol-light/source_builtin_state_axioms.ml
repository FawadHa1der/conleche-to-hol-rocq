(* Axiom and pinned-package acceptance preserves the constructed primitive
   checker state, including the retained compiler-reduction certificates. *)
open Con_leche;;
open Source_axiom_model;;
open Source_axiom_persistence;;
open Source_decl_native;;
open Source_structure_declarations;;
open Source_builtin_declarations;;
open Source_builtin_state_values;;
let SOURCE_AXIOM_STAGE_LOOKUP_GROWTH = prove
 (`!r env cv out. source_checkAxiomStage r env cv=INR out ==> source_lookupGrowth env out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_RUN;SOURCE_LOOKUP_GROWTH];
    SUBGOAL_THEN `source_lookupGrowth env(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CHECKED_CONS_GROWTH THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
    MP_TAC(SPECL[`env:kenv`;`cv:constant_val`;`out:kenv`]SOURCE_CHECK_AXIOM_AFTER_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_LOOKUP_GROWTH]]);;
let SOURCE_BUILTIN_STATE_AXIOM = prove
 (`!S cval env mode fuel cv out. SetTheory S /\ source_builtinState S cval env /\ source_verifiedChecks mode /\
   source_checkAxiomStage(source_pureKnot mode fuel)env cv=INR out ==>
   source_builtinState S(source_axiomStageReading S cval env cv)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BUILTIN_STATE_KNOT];ALL_TAC] THEN
  UNDISCH_TAC `source_builtinState S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_INVARIANT];
    ASM_MESON_TAC[SOURCE_STRUCTURE_AXIOM];
    ASM_MESON_TAC[SOURCE_BUILTIN_AXIOM];
    MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_LOOKUP_GROWTH]]);;
let SOURCE_BUILTIN_STATE_QUOTIENT = prove
 (`!S cval env kind cv out. SetTheory S /\ source_builtinState S cval env /\ source_checkQuotient env kind cv=INR out ==>
   source_builtinState S(source_quotientReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN;SOURCE_QUOTIENT_READING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BUILTIN_STATE_BASIS]);;
let SOURCE_BUILTIN_STATE_PINNED_INDUCTIVE = prove
 (`!S cval env kind checkBlock r block np out. SetTheory S /\ source_builtinState S cval env /\ source_basisPinHit block=SOME kind /\
   source_checkInductiveWith checkBlock r env block np=INR out ==>
   source_builtinState S(source_basisReading kind S cval)out`,
  MESON_TAC[SOURCE_INDUCTIVE_BASIS_FIRST;SOURCE_BUILTIN_STATE_BASIS]);;
let source_builtin_state_axioms_theorems = [
 "SOURCE_AXIOM_STAGE_LOOKUP_GROWTH",SOURCE_AXIOM_STAGE_LOOKUP_GROWTH;
 "SOURCE_BUILTIN_STATE_AXIOM",SOURCE_BUILTIN_STATE_AXIOM;
 "SOURCE_BUILTIN_STATE_QUOTIENT",SOURCE_BUILTIN_STATE_QUOTIENT;
 "SOURCE_BUILTIN_STATE_PINNED_INDUCTIVE",SOURCE_BUILTIN_STATE_PINNED_INDUCTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN STATE AXIOMS VERIFIED] %s\n%!" name)source_builtin_state_axioms_theorems;;
