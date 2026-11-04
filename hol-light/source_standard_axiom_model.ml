(* Both accepted standard axioms are constructed from the actual stored pins. *)
open Con_leche;;
open Graded_kernel;;
open Source_declaration_checks;;
open Source_semantic_services;;
open Source_value_scope;;
open Source_axiom_pins;;
open Source_axiom_install;;
open Source_axiom_readings;;
open Source_axiom_members;;
open Source_choice_values;;
let SOURCE_STD_AXIOM_READING = new_definition
 `source_stdAxiomReading S cval env cv phi=if cv_name cv=source_propextName then st_pt S else
   source_choiceValue S (source_axiomHead S cval env phi source_nonemptyName [LParam uParamName])(phi uParamName)`;;
let SOURCE_STD_CTOR_REBUILD = prove
 (`CICtor(toConstantVal source_iffIntroA)2 2=source_iffIntroA /\
   CICtor(toConstantVal source_nonemptyIntroA)1 1=source_nonemptyIntroA`,
  REWRITE_TAC[SOURCE_IFF_INTRO_A; SOURCE_NONEMPTY_INTRO_A; toConstantVal]);;
let SOURCE_STD_AXIOM_NAMES = prove
 (`cv_name source_propextA=source_propextName /\ cv_name source_choiceA=source_choiceName /\
   ~(source_choiceName=source_propextName)`,
  REWRITE_TAC[SOURCE_PROPEXT_A; SOURCE_CHOICE_A; cv_name; SOURCE_PROPEXT_NAME; SOURCE_CHOICE_NAME;
    injectivity "kname"; distinctness "kname"]);;
let SOURCE_STD_AXIOM_STORED_PINS = prove
 (`!env cv. source_stdAxiomOk env cv ==>
   (cv=source_propextA /\ Env_find env eqName=SOME eqCI /\ Env_find env source_iffIntroName=SOME source_iffIntroA /\
    ?rules. Env_find env source_iffRecName=SOME(CIRec(toConstantVal source_iffRecA)4 4 rules)) \/
   (cv=source_choiceA /\ Env_find env source_nonemptyIntroName=SOME source_nonemptyIntroA /\
    ?rules. Env_find env source_nonemptyRecName=SOME(CIRec(toConstantVal source_nonemptyRecA)3 3 rules))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STD_AXIOM_OK] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_EQ_PRESENT; SOURCE_MATCHES_PIN_EXACT; SOURCE_CTOR_PIN_EXACT; SOURCE_REC_PIN_EXACT;
    SOURCE_STD_CTOR_REBUILD] THEN MESON_TAC[]);;
let SOURCE_STD_AXIOM_MEMBER = prove
 (`!S cval env cv phi rho. SetTheory S /\ EnvModel_pred S env cval /\ source_stdAxiomOk env cv ==>
   st_mem S (source_stdAxiomReading S cval env cv phi)(interp S cval env (cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:kenv`;`cv:constant_val`] SOURCE_STD_AXIOM_STORED_PINS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[SOURCE_STD_AXIOM_READING; SOURCE_STD_AXIOM_NAMES] THENL
   [ASM_MESON_TAC[SOURCE_PROPEXT_STORED_MEMBER]; ASM_MESON_TAC[SOURCE_CHOICE_STORED_MEMBER]]);;
let SOURCE_STD_AXIOM_INSTALL = prove
 (`!S cval env r cv. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\ source_stdAxiomOk env cv ==>
   GradedEnvModel S (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))
    (extend_cval(cv_name cv)(source_stdAxiomReading S cval env cv)cval) /\
   source_envScoped(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_AXIOM_WITNESS_INSTALL THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_STD_AXIOM_MEMBER; GEM_LEGACY];
    ASM_MESON_TAC[SOURCE_SCOPE_AXIOM]]);;
let source_standard_axiom_model_theorems = [
 "SOURCE_STD_CTOR_REBUILD",SOURCE_STD_CTOR_REBUILD;
 "SOURCE_STD_AXIOM_NAMES",SOURCE_STD_AXIOM_NAMES;
 "SOURCE_STD_AXIOM_STORED_PINS",SOURCE_STD_AXIOM_STORED_PINS;
 "SOURCE_STD_AXIOM_MEMBER",SOURCE_STD_AXIOM_MEMBER;
 "SOURCE_STD_AXIOM_INSTALL",SOURCE_STD_AXIOM_INSTALL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE STANDARD AXIOM MODEL VERIFIED] %s\n%!" name) source_standard_axiom_model_theorems;;
