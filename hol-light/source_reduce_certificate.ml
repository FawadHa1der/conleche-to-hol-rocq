(* The actual opaque gate constructs and retains each reduce identity law. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_native;;
open Source_constants;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
open Source_semantic_services;;
open Source_value_install;;
open Source_value_scope;;
open Source_axiom_pins;;
open Source_trust_pins;;
open Source_trust_stage;;
open Source_identity_certificate;;
let SOURCE_REDUCE_ELEM_NAME = new_definition
 `source_reduceElemName c=if c=source_reduceNatName then natName else source_boolName`;;
let SOURCE_REDUCE_ELEMENT_NAME = prove
 (`!c. source_reduceElemTy c=EConst(source_reduceElemName c)[]`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_ELEM_TY; SOURCE_REDUCE_ELEM_NAME] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;
let SOURCE_REDUCE_NAMES_DISTINCT = prove
 (`~(source_reduceBoolName=source_reduceNatName)`,
  REWRITE_TAC[SOURCE_REDUCE_BOOL_NAME; SOURCE_REDUCE_NAT_NAME; injectivity "kname"; CONS_11; ARITH_EQ]);;
let SOURCE_REDUCE_STORED_HEADER = prove
 (`!env cv. source_reduceStoredOk (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))(cv_name cv) ==>
   cv=source_reduceOpCvA(cv_name cv)`,
  REWRITE_TAC[SOURCE_REDUCE_STORED_EXACT; ENV_FIND; env_consts; find_const; ci_name; toConstantVal;
    injectivity "option"; injectivity "constant_info"]);;
let SOURCE_REDUCE_PINNED_TYPE = prove
 (`!c. cv_type(source_reduceOpCvA c)=EForall (source_reduceElemTy c)(source_reduceElemTy c)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_OP_CV_A] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_REDUCE_OP_RAW; cv_type; SOURCE_REDUCE_ELEM_TY; SOURCE_REDUCE_NAMES_DISTINCT]);;
let SOURCE_REDUCE_STORED_TYPE = prove
 (`!env cv. source_reduceStoredOk (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))(cv_name cv) ==>
   cv_type cv=EForall (source_reduceElemTy(cv_name cv))(source_reduceElemTy(cv_name cv))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`env:kenv`;`cv:constant_val`] SOURCE_REDUCE_STORED_HEADER)
   (ASSUME `source_reduceStoredOk (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))(cv_name cv)`)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `cv_type`) THEN REWRITE_TAC[SOURCE_REDUCE_PINNED_TYPE]);;
let SOURCE_REDUCE_IDENTITY = prove
 (`!S cval env r cv value out phi rho a. SetTheory S /\ GradedEnvModel S env cval /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkOpaqueStage r env cv value=INR out /\
   MEM(cv_name cv)source_reduceOpNames /\ st_mem S a(interp S cval env (source_reduceElemTy(cv_name cv))phi rho) ==>
   st_app S (interp S cval env value phi rho)a=a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`out:kenv`] SOURCE_CHECK_OPAQUE_STAGE_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`out:kenv`;`cv_name cv`;`value:kexpr`] SOURCE_CHECK_REDUCE_CERTIFICATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`out:kenv`] SOURCE_CHECK_OPAQUE_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_type cv=EForall (source_reduceElemTy(cv_name cv))(source_reduceElemTy(cv_name cv))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_REDUCE_STORED_TYPE THEN EXISTS_TAC `env:kenv` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `cv:constant_val`;`value:kexpr`;`rho:num->V`] SOURCE_DECLARATION_VALUE_TYPED) THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `cv:constant_val`;`rho:num->V`] SOURCE_DECLARATION_TYPE) THEN
  ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams (cv_lparams cv)value` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_VALUE_SCOPE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_defeqClaim S cval env phi 0 value(source_reduceDeclPin(cv_name cv))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLOSED_IDENTITY THEN MAP_EVERY EXISTS_TAC
   [`source_reduceElemName(cv_name cv)`;`cv_lparams cv`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_REDUCE_ELEMENT_NAME; SOURCE_REDUCE_DECL_PIN]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GradedDenoted]);;
let SOURCE_REDUCE_INSTALLED_IDENTITY = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkOpaqueStage r env cv value=INR out /\ MEM(cv_name cv)source_reduceOpNames ==>
   GradedEnvModel S out (extend_cval(cv_name cv)(source_valueReading S cval env value)cval) /\ source_envScoped out /\
   (!phi rho a. st_mem S a(interp S cval env (source_reduceElemTy(cv_name cv))phi rho) ==>
     st_app S ((extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(cv_name cv)phi)a=a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedEnvModel S out (extend_cval(cv_name cv)(source_valueReading S cval env value)cval) /\ source_envScoped out`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_MODEL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[extend_cval] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_checkValue r env cv value=INR T` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN; SOURCE_CHECK_OPAQUE_RUN]; ALL_TAC] THEN
  SUBGOAL_THEN `source_valueReading S cval env value phi=interp S cval env value phi rho` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_VALUE_READING]; ASM_MESON_TAC[SOURCE_REDUCE_IDENTITY]]);;
let source_reduce_certificate_theorems = [
 "SOURCE_REDUCE_ELEMENT_NAME",SOURCE_REDUCE_ELEMENT_NAME;
 "SOURCE_REDUCE_NAMES_DISTINCT",SOURCE_REDUCE_NAMES_DISTINCT;
 "SOURCE_REDUCE_STORED_HEADER",SOURCE_REDUCE_STORED_HEADER;
 "SOURCE_REDUCE_PINNED_TYPE",SOURCE_REDUCE_PINNED_TYPE;
 "SOURCE_REDUCE_STORED_TYPE",SOURCE_REDUCE_STORED_TYPE;
 "SOURCE_REDUCE_IDENTITY",SOURCE_REDUCE_IDENTITY;
 "SOURCE_REDUCE_INSTALLED_IDENTITY",SOURCE_REDUCE_INSTALLED_IDENTITY];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE REDUCE CERTIFICATE VERIFIED] %s\n%!" name) source_reduce_certificate_theorems;;
