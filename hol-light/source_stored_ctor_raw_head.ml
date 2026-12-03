(* The retained actual return check identifies the raw constructor
   result head at the exact stored mutual member. *)
open Con_leche;;
open Source_block_shape;;
open Source_stored_ctor_return_guards;;
open Source_checked_index_parts;;
open Source_projected_member_metadata;;
open Source_telescope_return_prefix;;
open Source_literal_formers;;
open Source_block_telescope;;
let SOURCE_STORED_CTOR_RAW_RETURN_HEAD = prove
 (`!D m cv nf n. source_lfpCtorReturnGuard D m cv nf /\ source_nthOption(source_lfpNames D)m=SOME n ==>
   getAppFn(source_piResult(cv_type cv))=EConst n(MAP LParam(cv_lparams cv))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `name:kname=n` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_NTH;injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`n:kname`;`cv_lparams cv`;`LENGTH(source_lfpParams D)`;`ni:num`;
    `cv:constant_val`;`nf:num`]SOURCE_CHECKED_RAW_RETURN_PARTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
    (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`LENGTH(source_lfpParams D)`;`cv_type cv`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN MAP_EVERY X_GEN_TAC[`A:kexpr`;`B:kexpr`] THEN DISCH_TAC THEN
    MP_TAC(AP_TERM `getAppFn:kexpr->kexpr`(ASSUME `body=EForall A B`)) THEN
    REWRITE_TAC[ASSUME `getAppFn body=EConst n(MAP LParam(cv_lparams cv))`;getAppFn;distinctness "kexpr"];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis ps raw=cv_type cv`)] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=raw`)] THEN
  ASM_REWRITE_TAC[SOURCE_PI_RESULT_MK_PIS]);;
let source_stored_ctor_raw_head_theorems=["SOURCE_STORED_CTOR_RAW_RETURN_HEAD",SOURCE_STORED_CTOR_RAW_RETURN_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR RAW HEAD VERIFIED] %s\n%!" name)source_stored_ctor_raw_head_theorems;;
