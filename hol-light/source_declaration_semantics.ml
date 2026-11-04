(* Accepted common/value checks consume the actual six-slot source theorem.
   Installation and preservation are subsequent obligations. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_context;;
open Source_claims;;
open Source_full;;
open Source_defeq;;
open Source_constants;;
open Source_prop_execution;;
open Source_iota_fit;;
open Source_fast_head;;
open Source_semantic_services;;
open Source_knot_sound;;
open Source_declaration_checks;;
let SOURCE_DECLARATION_CLOSED_GOOD = prove
 (`!S cval env phi rho ks e. source_closedWithParams ks e ==>
    source_iotaGood S cval env phi 0 [] rho e /\ source_readAt 0 e=e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READER_CLOSED_GOOD THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_NO_FVARS THEN ASM_REWRITE_TAC[]]);;
let SOURCE_DECLARATION_SORT_CLAIM = prove
 (`!S cval env phi r d st u. source_callsSound S cval env phi r /\ source_ensureSort r env d st=INR u ==>
    source_redClaim S cval env phi d st (ESort u)`,
  REWRITE_TAC[SOURCE_CALLS_SOUND] THEN MESON_TAC[SOURCE_ENSURE_SORT_SUCCESS]);;
let SOURCE_DECLARATION_UNIVERSE = prove
 (`!S cval env phi r cv. SetTheory S /\ source_callsSound S cval env phi r /\ source_checkConstantVal r env cv=INR T ==>
    ?u. !rho. GradedDenoted S cval env (cv_type cv) phi rho /\
      st_mem S (interp S cval env (cv_type cv) phi rho) (st_typeU S (Level_eval phi u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams (cv_lparams cv) (cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`] SOURCE_CHECK_CONSTANT_RUN) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN EXISTS_TAC `u:klevel` THEN X_GEN_TAC `rho:num->V` THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `cv_lparams cv`;`cv_type cv`] SOURCE_DECLARATION_CLOSED_GOOD) THEN ASM_REWRITE_TAC[SOURCE_IOTA_GOOD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`0`;`cv_type cv`;`st:kexpr`;
    `u:klevel`;`[]:kexpr list`;`rho:num->V`] SOURCE_FULL_TYPE_IN_SORT) THEN
  ASM_REWRITE_TAC[GSat] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND]; ASM_MESON_TAC[SOURCE_DECLARATION_SORT_CLAIM]]);;
let SOURCE_DECLARATION_TYPE = prove
 (`!S cval env phi r cv rho. SetTheory S /\ source_callsSound S cval env phi r /\ source_checkConstantVal r env cv=INR T ==>
    source_gradedTy S cval env phi rho (cv_type cv)`,
  REWRITE_TAC[SOURCE_GRADEDTY] THEN MESON_TAC[SOURCE_DECLARATION_UNIVERSE; ST_ISTY_OF_MEM_TYPEU]);;
let SOURCE_DECLARATION_VALUE_TYPED = prove
 (`!S cval env phi r cv value rho. SetTheory S /\ source_callsSound S cval env phi r /\
    source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T ==>
    GradedDenoted S cval env value phi rho /\
    st_mem S (interp S cval env value phi rho) (interp S cval env (cv_type cv) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams (cv_lparams cv) value /\ source_closedWithParams (cv_lparams cv) (cv_type cv)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_VALUE_SCOPE; SOURCE_CHECK_CONSTANT_SCOPE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi 0 [] rho value /\ source_readAt 0 value=value /\
    source_iotaGood S cval env phi 0 [] rho (cv_type cv) /\ source_readAt 0 (cv_type cv)=cv_type cv` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DECLARATION_CLOSED_GOOD]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`] SOURCE_CHECK_VALUE_RUN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fullClaim S cval env phi 0 value ty /\ source_defeqClaim S cval env phi 0 ty (cv_type cv)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`0`;`[]:kexpr list`;`rho:num->V`;
    `value:kexpr`;`ty:kexpr`] SOURCE_READER_FULL_FACTS) THEN ASM_REWRITE_TAC[GSat] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env value phi rho` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`0`;`value:kexpr`;`ty:kexpr`;
      `[]:kexpr list`;`rho:num->V`] SOURCE_FULL_AT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IOTA_GOOD]) THEN ASM_REWRITE_TAC[GSat] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho (cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DECLARATION_TYPE THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt 0 ty) phi rho=interp S cval env (cv_type cv) phi rho` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`0`;`ty:kexpr`;`cv_type cv`;
      `[]:kexpr list`;`rho:num->V`] SOURCE_DEFEQ_AT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IOTA_GOOD; SOURCE_GRADEDTY]) THEN
    ASM_REWRITE_TAC[GSat] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[ST_ISTY_NE_PT];
    ASM_MESON_TAC[]]);;
let SOURCE_DECLARATION_CORE_TYPE = prove
 (`!S cval env phi mode cv rho. source_envServices S cval env phi /\ source_hereditaryServices S cval env phi /\ source_verifiedChecks mode /\
    source_checkConstantVal (source_core mode) env cv=INR T ==> source_gradedTy S cval env phi rho (cv_type cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DECLARATION_TYPE THEN EXISTS_TAC `source_core mode` THEN
  ASM_MESON_TAC[SOURCE_CORE_SOUND; SOURCE_ENV_SERVICES]);;
let SOURCE_DECLARATION_CORE_VALUE = prove
 (`!S cval env phi mode cv value rho. source_envServices S cval env phi /\ source_hereditaryServices S cval env phi /\ source_verifiedChecks mode /\
    source_checkConstantVal (source_core mode) env cv=INR T /\ source_checkValue (source_core mode) env cv value=INR T ==>
    GradedDenoted S cval env value phi rho /\ st_mem S (interp S cval env value phi rho) (interp S cval env (cv_type cv) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DECLARATION_VALUE_TYPED THEN EXISTS_TAC `source_core mode` THEN
  ASM_MESON_TAC[SOURCE_CORE_SOUND; SOURCE_ENV_SERVICES]);;
let source_declaration_semantics_theorems = [
 "SOURCE_DECLARATION_CLOSED_GOOD",SOURCE_DECLARATION_CLOSED_GOOD;
 "SOURCE_DECLARATION_SORT_CLAIM",SOURCE_DECLARATION_SORT_CLAIM;
 "SOURCE_DECLARATION_UNIVERSE",SOURCE_DECLARATION_UNIVERSE;
 "SOURCE_DECLARATION_TYPE",SOURCE_DECLARATION_TYPE;
 "SOURCE_DECLARATION_VALUE_TYPED",SOURCE_DECLARATION_VALUE_TYPED;
 "SOURCE_DECLARATION_CORE_TYPE",SOURCE_DECLARATION_CORE_TYPE;
 "SOURCE_DECLARATION_CORE_VALUE",SOURCE_DECLARATION_CORE_VALUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE DECLARATION SEMANTICS VERIFIED] %s\n%!" name) source_declaration_semantics_theorems;;
