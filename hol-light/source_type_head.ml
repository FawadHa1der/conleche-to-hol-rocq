(* Source type-sort classification at free-variable and constant heads. *)
open Con_leche;;
open Level_zeroness;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_constants;;
open Source_prop_read;;
open Source_prop_inst;;
open Source_prop_opening;;
open Source_prop_levels;;
open Source_identity_unwrap;;
open Source_nat_reduction;;
open Source_iota_fit;;
open Source_type_application;;
let () = Printf.printf "[SOURCE TYPE HEAD] SOURCE_READER_SPINE_GOOD\n%!";;
let SOURCE_READER_SPINE_GOOD = prove
 (`!e S cval env phi d Gamma rho. source_iotaGood S cval env phi d Gamma rho e ==>
    source_iotaGood S cval env phi d Gamma rho (getAppFn e) /\ ALL (source_iotaGood S cval env phi d Gamma rho) (getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[getAppFn; getAppArgs; ALL; ALL_APPEND] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IOTA_GOOD; SOURCE_FRAME_APP; SOURCE_CTX_APP; SOURCE_LEAVES_GR_APP]) THEN
  REWRITE_TAC[SOURCE_IOTA_GOOD] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE TYPE HEAD] SOURCE_READER_FULL_FACTS\n%!";;
let SOURCE_READER_FULL_FACTS = prove
 (`!S cval env phi d Gamma rho e ty. source_iotaGood S cval env phi d Gamma rho e /\ GSat S cval env Gamma phi rho /\
    source_fullClaim S cval env phi d e ty ==>
    source_iotaGood S cval env phi d Gamma rho ty /\ source_gradedTy S cval env phi rho (source_readAt d ty) /\
    st_mem S (interp S cval env (source_readAt d e) phi rho) (interp S cval env (source_readAt d ty) phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_FULL_CLAIM] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]);;
let () = Printf.printf "[SOURCE TYPE HEAD] SOURCE_READER_FVAR_FACTS\n%!";;
let SOURCE_READER_FVAR_FACTS = prove
 (`!S cval env phi d Gamma rho i ty. source_iotaGood S cval env phi d Gamma rho (EFVar i ty) /\ GSat S cval env Gamma phi rho ==>
    source_iotaGood S cval env phi d Gamma rho ty /\ source_gradedTy S cval env phi rho (source_readAt d ty) /\
    st_mem S (interp S cval env (source_readAt d (EFVar i ty)) phi rho) (interp S cval env (source_readAt d ty) phi rho)`,
  MESON_TAC[SOURCE_READER_FULL_FACTS; SOURCE_FULL_FVAR]);;
let SOURCE_MAP_PW_INV = prove
 (`!ps us opt pw. source_mapPW ps us opt=SOME pw ==> ?pw0. opt=SOME pw0 /\ pw=uc_substPW ps us pw0`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:((kname list) option) option` (cases "option")) THEN
  REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE TYPE HEAD] SOURCE_HEAD_TYPE_ZERO_CASES\n%!";;
let SOURCE_HEAD_TYPE_ZERO_CASES = prove
 (`!env root head n pw. source_headTypePW env root 0 head n=SOME pw ==>
    (?i ty. head=EFVar i ty /\ source_residualPW (source_peelPisW env n ty)=SOME pw) \/
    (?c us ci pw0. head=EConst c us /\ Env_find env c=SOME ci /\ LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\
      source_residualPW (source_peelPisW env n (cv_type(toConstantVal ci)))=SOME pw0 /\ pw=uc_substPW (cv_lparams(toConstantVal ci)) us pw0)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `head:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_HEAD_TYPE_PW; LT; distinctness "option"; distinctness "kexpr"; injectivity "kexpr"; LET_DEF; LET_END_DEF] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"]) THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"]) THEN ASM_MESON_TAC[SOURCE_MAP_PW_INV]);;
let () = Printf.printf "[SOURCE TYPE HEAD] SOURCE_HEAD_TYPE_ZERO_SOUND\n%!";;
let SOURCE_HEAD_TYPE_ZERO_SOUND = prove
 (`!S cval env phi d Gamma rho root head args pw. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho head /\
    ALL (source_iotaGood S cval env phi d Gamma rho) args /\
    source_gradedTy S cval env phi rho (mkAppN (source_readAt d head) (MAP (source_readAt d) args)) /\
    source_headTypePW env root 0 head (LENGTH args)=SOME pw /\ uc_pwHolds phi pw ==>
    st_mem S (interp S cval env (mkAppN (source_readAt d head) (MAP (source_readAt d) args)) phi rho) (st_typeU S 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:kenv`;`root:kexpr`;`head:kexpr`;`LENGTH (args:kexpr list)`;`pw:(kname list) option`] SOURCE_HEAD_TYPE_ZERO_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `c:kname` (X_CHOOSE_THEN `us:klevel list` (X_CHOOSE_THEN `ci:constant_info` (X_CHOOSE_THEN `pw0:(kname list) option` STRIP_ASSUME_TAC))))) THENL
   [SUBST_ALL_TAC(ASSUME `head=EFVar i ty`) THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`i:num`;`ty:kexpr`] SOURCE_READER_FVAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`source_peelPisW env (LENGTH (args:kexpr list)) ty`;`pw:(kname list) option`] SOURCE_RESIDUAL_PW_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:klevel` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `Level_eval phi u=0` ASSUME_TAC THENL [ASM_MESON_TAC[UC_ZERONESS_HOLDS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`args:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`ty:kexpr`;`source_readAt d (EFVar i ty)`;`u:klevel`] SOURCE_FORMER_APPLICATION) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY; ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `head=EConst c us`) THEN
  SUBGOAL_THEN `source_fullClaim S cval env phi d (EConst c us) (source_instantiateLevels (cv_lparams(toConstantVal ci)) us (cv_type(toConstantVal ci)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONSTANT_INFER THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`EConst c us`;
    `source_instantiateLevels (cv_lparams(toConstantVal ci)) us (cv_type(toConstantVal ci))`] SOURCE_READER_FULL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`source_peelPisW env (LENGTH (args:kexpr list)) (cv_type(toConstantVal ci))`;`pw0:(kname list) option`] SOURCE_RESIDUAL_PW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:klevel` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_peelPisW env (LENGTH (args:kexpr list)) (source_instantiateLevels (cv_lparams(toConstantVal ci)) us (cv_type(toConstantVal ci)))=SOME(ESort(uc_subst (cv_lparams(toConstantVal ci)) us u))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PEEL_SORT_LEVELS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Level_eval phi (uc_subst (cv_lparams(toConstantVal ci)) us u)=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PW_ZERO_AFTER_SUBSTITUTION THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`args:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;
    `source_instantiateLevels (cv_lparams(toConstantVal ci)) us (cv_type(toConstantVal ci))`;`source_readAt d (EConst c us)`;`uc_subst (cv_lparams(toConstantVal ci)) us u`] SOURCE_FORMER_APPLICATION) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY; ST_ISTY_NE_PT]);;
let SOURCE_TYPE_SORT_HEAD = prove
 (`!S cval env phi d Gamma rho ty pw. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    (!A B. ~(ty=EForall A B)) /\ (!u. ~(ty=ESort u)) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    source_gradedTy S cval env phi rho (source_readAt d ty) /\ source_typeSortPW env ty=SOME pw /\ uc_pwHolds phi pw ==>
    st_mem S (interp S cval env (source_readAt d ty) phi rho) (st_typeU S 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_headTypePW env ty 0 (getAppFn ty) (LENGTH (getAppArgs ty))=SOME pw` ASSUME_TAC THENL
   [UNDISCH_TAC `source_typeSortPW env ty=SOME pw` THEN REWRITE_TAC[SOURCE_TYPE_SORT_PW] THEN
    ASM_SIMP_TAC[SOURCE_TYPE_SORT_GO_HEAD; SOURCE_NUM_ARGS_LENGTH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ty:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`] SOURCE_READER_SPINE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;
    `ty:kexpr`;`getAppFn ty`;`getAppArgs ty`;`pw:(kname list) option`] SOURCE_HEAD_TYPE_ZERO_SOUND) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_READ_MKAPPN; MKAPPN_GETAPP]);;
let source_type_head_theorems = [
 "SOURCE_READER_SPINE_GOOD",SOURCE_READER_SPINE_GOOD;
 "SOURCE_READER_FULL_FACTS",SOURCE_READER_FULL_FACTS;
 "SOURCE_READER_FVAR_FACTS",SOURCE_READER_FVAR_FACTS;
 "SOURCE_MAP_PW_INV",SOURCE_MAP_PW_INV;
 "SOURCE_HEAD_TYPE_ZERO_CASES",SOURCE_HEAD_TYPE_ZERO_CASES;
 "SOURCE_HEAD_TYPE_ZERO_SOUND",SOURCE_HEAD_TYPE_ZERO_SOUND;
 "SOURCE_TYPE_SORT_HEAD",SOURCE_TYPE_SORT_HEAD];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TYPE HEAD VERIFIED] %s\n%!" name) source_type_head_theorems;;
