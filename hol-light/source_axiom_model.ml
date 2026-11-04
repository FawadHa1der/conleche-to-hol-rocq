(* Constructed witnesses for every successful source axiom branch. The
   retained reduce invariant is supplied by certified opaque declarations. *)
open Con_leche;;
open Graded_kernel;;
open Source_declaration_checks;;
open Source_semantic_services;;
open Source_value_scope;;
open Source_quotient_stage;;
open Source_axiom_pins;;
open Source_trust_pins;;
open Source_standard_axiom_model;;
open Source_trust_compiler_model;;
open Source_of_reduce_model;;
open Source_axiom_stage;;
let SOURCE_REDUCE_INVARIANT = new_definition
 `source_reduceInvariant S cval env <=> !c. MEM c source_reduceOpNames /\ source_reduceStoredOk env c ==>
   source_reduceIdentity S cval env c`;;
let SOURCE_AXIOM_STAGE_READING = new_definition
 `source_axiomStageReading S cval env cv = if cv_name cv=quotSoundName then cval
   else if source_stdAxiomOk env cv then extend_cval(cv_name cv)(source_stdAxiomReading S cval env cv)cval
   else if cv_name cv=source_trustCompilerName then extend_cval(cv_name cv)(cval source_trueIntroName)cval
   else if cv_name cv=source_ofReduceNatName \/ cv_name cv=source_ofReduceBoolName then extend_cval(cv_name cv)(\phi. st_pt S)cval
   else cval`;;
let SOURCE_OF_REDUCE_OPERATION = prove
 (`!n. MEM (source_ofReduceOp n) source_reduceOpNames`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_OF_REDUCE_OP; SOURCE_REDUCE_OP_NAMES; MEM] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_REDUCE_INVARIANT_OF_REDUCE = prove
 (`!S cval env cv. source_reduceInvariant S cval env /\ source_ofReduceAxOk env cv ==>
   source_reduceIdentity S cval env (source_ofReduceOp(cv_name cv))`,
  REWRITE_TAC[SOURCE_REDUCE_INVARIANT; SOURCE_OF_REDUCE_AX_OK; LET_DEF; LET_END_DEF] THEN
  MESON_TAC[SOURCE_OF_REDUCE_OPERATION]);;
let SOURCE_REDUCE_INVARIANT_EMPTY = prove
 (`!S cval. source_reduceInvariant S cval Env_empty`,
  REWRITE_TAC[SOURCE_REDUCE_INVARIANT; SOURCE_REDUCE_STORED_EXACT; ENV_FIND; ENV_EMPTY; env_consts;
    find_const; distinctness "option"]);;
let SOURCE_AXIOM_STAGE_MODEL = prove
 (`!S cval env r cv out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_reduceInvariant S cval env /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkAxiomStage r env cv=INR out ==>
   GradedEnvModel S out (source_axiomStageReading S cval env cv) /\ source_envScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_GRADED];
    MP_TAC(SPECL [`env:kenv`;`cv:constant_val`;`out:kenv`] SOURCE_CHECK_AXIOM_AFTER_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN
    ASM_MESON_TAC[SOURCE_STD_AXIOM_INSTALL; SOURCE_TRUST_COMPILER_INSTALL; SOURCE_OF_REDUCE_INSTALL;
      SOURCE_REDUCE_INVARIANT_OF_REDUCE]]);;
let source_axiom_model_theorems = [
 "SOURCE_OF_REDUCE_OPERATION",SOURCE_OF_REDUCE_OPERATION;
 "SOURCE_REDUCE_INVARIANT_OF_REDUCE",SOURCE_REDUCE_INVARIANT_OF_REDUCE;
 "SOURCE_REDUCE_INVARIANT_EMPTY",SOURCE_REDUCE_INVARIANT_EMPTY;
 "SOURCE_AXIOM_STAGE_MODEL",SOURCE_AXIOM_STAGE_MODEL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AXIOM MODEL VERIFIED] %s\n%!" name) source_axiom_model_theorems;;
