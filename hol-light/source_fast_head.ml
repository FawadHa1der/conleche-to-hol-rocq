(* A positive actual head-proof reader result denotes the proof point. *)
open Con_leche;;
open Level_zeroness;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_parameters;;
open Source_constants;;
open Source_iota_fit;;
open Source_prop_read;;
open Source_identity_unwrap;;
open Source_type_head;;
open Source_type_sort;;
open Source_level_support;;
let SOURCE_READER_CLOSED_GOOD = prove
 (`!S cval env phi rho e. source_fvarRange e=0 /\ source_bvarBound e=0 ==>
    source_iotaGood S cval env phi 0 [] rho e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CTXOKS; SOURCE_LEAVESGR; SOURCE_ZERO_RANGE_LEAVES; LENGTH; MEM]);;
let SOURCE_READER_RAW_PROP = prove
 (`!S cval env phi rho c ci pw. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    Env_find env c=SOME ci /\ source_typeSortPW env (cv_type(toConstantVal ci))=SOME pw /\ uc_pwHolds phi pw ==>
    st_mem S (interp S cval env (cv_type(toConstantVal ci)) phi rho) (st_typeU S 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt 0 (cv_type(toConstantVal ci))=cv_type(toConstantVal ci)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_NO_FVARS THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`0`;`[]:kexpr list`;`rho:num->V`;
    `cv_type(toConstantVal ci)`;`pw:(kname list) option`] SOURCE_TYPE_SORT_POSITIVE) THEN
  ASM_REWRITE_TAC[GSat] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READER_CLOSED_GOOD THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];
    MATCH_MP_TAC SOURCE_RAW_TYPE_GRADED THEN EXISTS_TAC `c:kname` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_READER_CONST_POINT = prove
 (`!S cval env phi rho c us ci pw. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    Env_find env c=SOME ci /\ LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\
    source_typeSortPW env (cv_type(toConstantVal ci))=SOME pw /\ uc_pwHolds phi (uc_substPW (cv_lparams(toConstantVal ci)) us pw) ==>
    interp S cval env (EConst c us) phi rho=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (cv_type(toConstantVal ci))
    (\n. Level_eval phi (uc_subst_go (cv_lparams(toConstantVal ci)) us n)) rho) (st_typeU S 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READER_RAW_PROP THEN MAP_EVERY EXISTS_TAC [`c:kname`;`pw:(kname list) option`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `uc_pwHolds phi (uc_substPW (cv_lparams(toConstantVal ci)) us pw)` THEN REWRITE_TAC[UC_SUBST_PW_HOLDS]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (cv_type(toConstantVal ci)) (\n. Level_eval phi (uc_subst_go (cv_lparams(toConstantVal ci)) us n)) rho=
    interp S cval env (cv_type(toConstantVal ci)) (Level_substFn phi (cv_lparams(toConstantVal ci)) us) rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INTERP_PARAM_SUPPORT THEN EXISTS_TAC `cv_lparams(toConstantVal ci)` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS]; BETA_TAC THEN MATCH_MP_TAC SOURCE_SUBSTITUTIONS_AGREE THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`c:kname`;`ci:constant_info`;`phi:kname->num`;`rho:num->V`;`us:klevel list`] GEM_TYPE) THEN
  ASM_REWRITE_TAC[INTERP_INSTL] THEN STRIP_TAC THEN
  ASM_MESON_TAC[ST_MEM_UNIV_ZERO; st_typeU]);;
let SOURCE_FAST_HEAD_CASES = prove
 (`!env e. source_headProofPW env e=SOME(SOME []) ==>
    (?i ty. e=EFVar i ty /\ source_typeSortPW env ty=SOME(SOME [])) \/
    (?c us ci pw. e=EConst c us /\ Env_find env c=SOME ci /\ LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\
      source_typeSortPW env (cv_type(toConstantVal ci))=SOME pw /\ uc_substPW (cv_lparams(toConstantVal ci)) us pw=SOME [])`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_HEAD_PROOF_PW; distinctness "option"; injectivity "option"; distinctness "kexpr"; injectivity "kexpr"; LET_DEF; LET_END_DEF] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"]) THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_MAP_PW; distinctness "option"; injectivity "option"]) THEN
  ASM_MESON_TAC[SOURCE_MAP_PW_INV]);;
let SOURCE_FAST_HEAD_POINT = prove
 (`!S cval env phi d Gamma rho e. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho e /\ source_headProofPW env e=SOME(SOME []) ==>
    interp S cval env (source_readAt d e) phi rho=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`env:kenv`;`e:kexpr`] SOURCE_FAST_HEAD_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `c:kname` (X_CHOOSE_THEN `us:klevel list` (X_CHOOSE_THEN `ci:constant_info` (X_CHOOSE_THEN `pw:(kname list) option` STRIP_ASSUME_TAC))))) THENL
   [SUBST_ALL_TAC(ASSUME `e=EFVar i ty`) THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`i:num`;`ty:kexpr`] SOURCE_READER_FVAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d ty) phi rho) (st_typeU S 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_TYPE_SORT_POSITIVE THEN MAP_EVERY EXISTS_TAC [`Gamma:kexpr list`;`SOME ([]:kname list)`] THEN
      ASM_REWRITE_TAC[UC_PW_HOLDS; ALL]; ASM_MESON_TAC[ST_MEM_UNIV_ZERO; st_typeU]];
    SUBST_ALL_TAC(ASSUME `e=EConst c us`) THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN
    MATCH_MP_TAC SOURCE_READER_CONST_POINT THEN MAP_EVERY EXISTS_TAC [`ci:constant_info`;`pw:(kname list) option`] THEN
    ASM_REWRITE_TAC[UC_PW_HOLDS; ALL]]);;
let source_fast_head_theorems = [
 "SOURCE_READER_CLOSED_GOOD",SOURCE_READER_CLOSED_GOOD;
 "SOURCE_READER_RAW_PROP",SOURCE_READER_RAW_PROP;
 "SOURCE_READER_CONST_POINT",SOURCE_READER_CONST_POINT;
 "SOURCE_FAST_HEAD_CASES",SOURCE_FAST_HEAD_CASES;
 "SOURCE_FAST_HEAD_POINT",SOURCE_FAST_HEAD_POINT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE FAST HEAD VERIFIED] %s\n%!" name) source_fast_head_theorems;;
