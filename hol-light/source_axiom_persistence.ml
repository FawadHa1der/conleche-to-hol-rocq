(* Source accepted axioms preserve the installed reduce certificates. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_value_scope;;
open Source_quotient_stage;;
open Source_axiom_pins;;
open Source_trust_pins;;
open Source_trust_stage;;
open Source_axiom_stage;;
open Source_axiom_model;;
open Source_reduce_persistence;;
let SOURCE_AXIOM_REDUCE_NAME_DECLINES = prove
 (`!env cv. MEM(cv_name cv)source_reduceOpNames ==>
   source_checkAxiomAfter env cv=source_fail SourceUnsupported SourceCoreReductionUnsupported`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_OP_NAMES; MEM; SOURCE_CHECK_AXIOM_AFTER; SOURCE_STD_AXIOM_OK] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_REDUCE_NAT_NAME; SOURCE_REDUCE_BOOL_NAME; SOURCE_TRUST_COMPILER_NAME;
    SOURCE_OF_REDUCE_NAT_NAME; SOURCE_OF_REDUCE_BOOL_NAME; SOURCE_PROPEXT_NAME; SOURCE_CHOICE_NAME;
    SOURCE_SORRY_NAME; SOURCE_LEAN_NAME; injectivity "kname"; distinctness "kname"; CONS_11; ARITH_EQ]);;
let SOURCE_AXIOM_AFTER_NOT_REDUCE = prove
 (`!env cv out. source_checkAxiomAfter env cv=INR out ==> ~MEM(cv_name cv)source_reduceOpNames`,
  MESON_TAC[SOURCE_AXIOM_REDUCE_NAME_DECLINES; SOURCE_FAIL; distinctness "sum"]);;
let SOURCE_AXIOM_STAGE_INVARIANT = prove
 (`!S cval env r cv out. GradedEnvModel S env cval /\ source_reduceInvariant S cval env /\
   source_checkAxiomStage r env cv=INR out ==>
   source_reduceInvariant S (source_axiomStageReading S cval env cv)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_RUN];
    SUBGOAL_THEN `~MEM(cv_name cv)source_reduceOpNames /\ Env_find env (cv_name cv)=NONE` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_AXIOM_AFTER_NOT_REDUCE; SOURCE_CHECK_CONSTANT_RUN]; ALL_TAC] THEN
    SUBGOAL_THEN `!w:(kname->num)->V. source_reduceInvariant S (extend_cval(cv_name cv)w cval)
      (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`]
       SOURCE_REDUCE_INVARIANT_OTHER_NAME) THEN ASM_REWRITE_TAC[ci_name; toConstantVal]; ALL_TAC] THEN
    MP_TAC(SPECL [`env:kenv`;`cv:constant_val`;`out:kenv`] SOURCE_CHECK_AXIOM_AFTER_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[]]);;
let SOURCE_AXIOM_STAGE_PRESERVES = prove
 (`!S cval env r cv out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_reduceInvariant S cval env /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkAxiomStage r env cv=INR out ==>
   GradedEnvModel S out (source_axiomStageReading S cval env cv) /\ source_envScoped out /\
   source_reduceInvariant S (source_axiomStageReading S cval env cv)out`,
  MESON_TAC[SOURCE_AXIOM_STAGE_MODEL; SOURCE_AXIOM_STAGE_INVARIANT]);;
let SOURCE_OPAQUE_STAGE_PRESERVES = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_reduceInvariant S cval env /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkOpaqueStage r env cv value=INR out ==>
   GradedEnvModel S out (extend_cval(cv_name cv)(source_valueReading S cval env value)cval) /\ source_envScoped out /\
   source_reduceInvariant S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_MODEL; SOURCE_REDUCE_INVARIANT_OPAQUE]);;
let SOURCE_DEFN_REDUCE_INVARIANT = prove
 (`!S cval env r cv value hint out. GradedEnvModel S env cval /\ source_reduceInvariant S cval env /\
   source_checkConstantVal r env cv=INR T /\ source_checkDefnVal r env cv value hint=INR out ==>
   source_reduceInvariant S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
    `source_valueReading S cval env value`] SOURCE_REDUCE_INVARIANT_NONAXIOM) THEN
  ASM_REWRITE_TAC[ci_name; toConstantVal; distinctness "constant_info"] THEN ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_THEOREM_REDUCE_INVARIANT = prove
 (`!S cval env r cv value out. GradedEnvModel S env cval /\ source_reduceInvariant S cval env /\
   source_checkConstantVal r env cv=INR T /\ source_checkThmVal r env cv value=INR out ==>
   source_reduceInvariant S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;
    `source_valueReading S cval env value`] SOURCE_REDUCE_INVARIANT_NONAXIOM) THEN
  ASM_REWRITE_TAC[ci_name; toConstantVal; distinctness "constant_info"] THEN ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let source_axiom_persistence_theorems = [
 "SOURCE_AXIOM_REDUCE_NAME_DECLINES",SOURCE_AXIOM_REDUCE_NAME_DECLINES;
 "SOURCE_AXIOM_AFTER_NOT_REDUCE",SOURCE_AXIOM_AFTER_NOT_REDUCE;
 "SOURCE_AXIOM_STAGE_INVARIANT",SOURCE_AXIOM_STAGE_INVARIANT;
 "SOURCE_AXIOM_STAGE_PRESERVES",SOURCE_AXIOM_STAGE_PRESERVES;
 "SOURCE_OPAQUE_STAGE_PRESERVES",SOURCE_OPAQUE_STAGE_PRESERVES;
 "SOURCE_DEFN_REDUCE_INVARIANT",SOURCE_DEFN_REDUCE_INVARIANT;
 "SOURCE_THEOREM_REDUCE_INVARIANT",SOURCE_THEOREM_REDUCE_INVARIANT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AXIOM PERSISTENCE VERIFIED] %s\n%!" name) source_axiom_persistence_theorems;;
