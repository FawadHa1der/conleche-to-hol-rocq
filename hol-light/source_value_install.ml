(* Concrete graded model extensions for values checked by the source core. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_syntax;;
open Source_constants;;
open Source_major;;
open Source_context;;
open Source_semantic_services;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
let SOURCE_CLOSED_BOUND_LEGACY = prove
 (`!e k. source_fvarRange e=0 /\ source_bvarBound e<=k ==> looseBVarsBounded k e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND; looseBVarsBounded; LEVEL_MAX_ZERO; NOT_SUC; UC_MAX_LE; SOURCE_PRE_LE; LE_0] THEN
  MESON_TAC[LE_SUC_LT]);;
let SOURCE_CLOSED_READING = prove
 (`!e ks S cval env phi rho rho'. source_closedWithParams ks e ==>
    interp S cval env e phi rho=interp S cval env e phi rho'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTERP_CLOSED_0 THEN MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN ASM_REWRITE_TAC[LE_REFL]);;
let SOURCE_LOOKUP_FRESH_ENTRY = prove
 (`!env ci c info. Env_find (MK_env (CONS ci (env_consts env)) (env_tables env)) c=SOME info ==>
    info=ci \/ Env_find env c=SOME info`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENV_FIND; env_consts; find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_GRADED_MODEL_EXTEND = prove
 (`!S env cval ci w. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env (ci_name ci)=NONE /\
    ~(ci_name ci=falseName) /\ ~(ci_name ci=emptyName) /\ ~(ci_name ci=eqName) /\
    (!phi rho. GradedDenoted S cval env (cv_type(toConstantVal ci)) phi rho /\
      st_IsTy S (interp S cval env (cv_type(toConstantVal ci)) phi rho) /\
      st_mem S (w phi) (interp S cval env (cv_type(toConstantVal ci)) phi rho)) /\
    (!v phi rho. const_value ci=SOME v ==> GradedDenoted S cval env v phi rho /\ w phi=interp S cval env v phi rho) ==>
    GradedEnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env)) (extend_cval (ci_name ci) w cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GradedEnvModel] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`ci:constant_info`;`\(cv:kname->(kname->num)->V). (w:(kname->num)->V)`;
      `cval:kname->(kname->num)->V`] EXTEND_ENVMODEL_PRED) THEN BETA_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[GEM_LEGACY; GRADED_STRUCTURAL]; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC GRADED_EXTEND THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LOOKUP_FRESH_ENTRY; GradedEnvModel]);;
let SOURCE_VALUE_READING = new_definition
 `source_valueReading S cval env value phi = interp S cval env value phi (\i. st_empty S)`;;
let SOURCE_CHECKED_VALUE_READING = prove
 (`!S cval env r cv value phi rho. source_checkValue r env cv value=INR T ==>
    source_valueReading S cval env value phi=interp S cval env value phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_VALUE_READING] THEN
  MATCH_MP_TAC SOURCE_CLOSED_READING THEN EXISTS_TAC `cv_lparams cv` THEN ASM_MESON_TAC[SOURCE_CHECK_VALUE_SCOPE]);;
let SOURCE_VALUE_INSTALL = prove
 (`!S cval env r cv value ci. SetTheory S /\ GradedEnvModel S env cval /\
    (!phi. source_callsSound S cval env phi r) /\ toConstantVal ci=cv /\
    (!v. const_value ci=SOME v ==> v=value) /\ source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T ==>
    GradedEnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env))
      (extend_cval (ci_name ci) (source_valueReading S cval env value) cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GRADED_MODEL_EXTEND THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `Env_find env (ci_name ci)=NONE /\ ~(ci_name ci=falseName) /\ ~(ci_name ci=emptyName) /\ ~(ci_name ci=eqName)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`] SOURCE_CHECK_CONSTANT_RUN) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ci_name] THEN ASM_REWRITE_TAC[SOURCE_RESERVED_BASIS_NAMES; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `source_valueReading S cval env value phi=interp S cval env value phi rho` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECKED_VALUE_READING];
      MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`cv:constant_val`;`rho:num->V`] SOURCE_DECLARATION_TYPE) THEN
      MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`cv:constant_val`;`value:kexpr`;`rho:num->V`] SOURCE_DECLARATION_VALUE_TYPED) THEN
      ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN MESON_TAC[]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `v:kexpr=value` SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`cv:constant_val`;`value:kexpr`;`rho:num->V`] SOURCE_DECLARATION_VALUE_TYPED) THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`cv:constant_val`;`value:kexpr`;`phi:kname->num`;`rho:num->V`] SOURCE_CHECKED_VALUE_READING) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let SOURCE_DEFN_INSTALL = prove
 (`!S cval env r cv value hint out. SetTheory S /\ GradedEnvModel S env cval /\
    (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\
    source_checkDefnVal r env cv value hint=INR out ==>
    GradedEnvModel S out (extend_cval (cv_name cv) (source_valueReading S cval env value) cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`cv:constant_val`;`value:kexpr`;
    `CIDefn cv value hint`] SOURCE_VALUE_INSTALL) THEN ASM_REWRITE_TAC[toConstantVal; ci_name; const_value; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_OPAQUE_INSTALL = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\
    (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\
    source_checkOpaqueVal r env cv value=INR out ==>
    GradedEnvModel S out (extend_cval (cv_name cv) (source_valueReading S cval env value) cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`cv:constant_val`;`value:kexpr`;
    `CIAxiom cv`] SOURCE_VALUE_INSTALL) THEN ASM_REWRITE_TAC[toConstantVal; ci_name; const_value; distinctness "option"]);;
let SOURCE_THEOREM_INSTALL = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\
    (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\
    source_checkThmVal r env cv value=INR out ==>
    GradedEnvModel S out (extend_cval (cv_name cv) (source_valueReading S cval env value) cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`cv:constant_val`;`value:kexpr`;
    `CIThm cv`] SOURCE_VALUE_INSTALL) THEN ASM_REWRITE_TAC[toConstantVal; ci_name; const_value; distinctness "option"]);;
let SOURCE_VALUE_INSTALL_GROWTH = prove
 (`!S cval env r cv value ci. SetTheory S /\ GradedEnvModel S env cval /\
    (!phi. source_callsSound S cval env phi r) /\ toConstantVal ci=cv /\
    (!v. const_value ci=SOME v ==> v=value) /\ source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T ==>
    GradedEnvModel S (MK_env (CONS ci (env_consts env)) (env_tables env))
      (extend_cval (ci_name ci) (source_valueReading S cval env value) cval) /\
    GradedTransfer S cval env (extend_cval (ci_name ci) (source_valueReading S cval env value) cval)
      (MK_env (CONS ci (env_consts env)) (env_tables env)) /\
    (!phi. extend_cval (ci_name ci) (source_valueReading S cval env value) cval (ci_name ci) phi=source_valueReading S cval env value phi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXTEND_CVAL_SAME] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_VALUE_INSTALL THEN MAP_EVERY EXISTS_TAC [`r:source_calls`;`cv:constant_val`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GRADED_TRANSFER_FRESH THEN ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN; ci_name]]);;
let source_value_install_theorems = [
 "SOURCE_VALUE_INSTALL_GROWTH",SOURCE_VALUE_INSTALL_GROWTH;
 "SOURCE_CLOSED_BOUND_LEGACY",SOURCE_CLOSED_BOUND_LEGACY;
 "SOURCE_CLOSED_READING",SOURCE_CLOSED_READING;
 "SOURCE_LOOKUP_FRESH_ENTRY",SOURCE_LOOKUP_FRESH_ENTRY;
 "SOURCE_GRADED_MODEL_EXTEND",SOURCE_GRADED_MODEL_EXTEND;
 "SOURCE_CHECKED_VALUE_READING",SOURCE_CHECKED_VALUE_READING;
 "SOURCE_VALUE_INSTALL",SOURCE_VALUE_INSTALL;
 "SOURCE_DEFN_INSTALL",SOURCE_DEFN_INSTALL;
 "SOURCE_OPAQUE_INSTALL",SOURCE_OPAQUE_INSTALL;
 "SOURCE_THEOREM_INSTALL",SOURCE_THEOREM_INSTALL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE VALUE INSTALL VERIFIED] %s\n%!" name) source_value_install_theorems;;
