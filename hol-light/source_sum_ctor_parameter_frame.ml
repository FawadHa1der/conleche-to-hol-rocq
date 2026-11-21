(* The accepted constructor signature and fitting raw parameter prefix
   construct the actual annotated frame for its remaining fields. *)
open Con_leche;;
open Source_sum_ctor_field_checks;;
open Source_opened_framed_type;;
open Source_ctor_parameter_exists;;
open Source_ctor_parameter_parts;;
let SOURCE_SUM_CTOR_PARAMETER_FRAME = prove
 (`!S cval env phi r support t lps np ni s prop large cv nf cvTa checked vars tail rho values.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked /\
   source_openPisAtFvars np(cv_type cv)0=SOME(vars,tail) /\
   source_spineFit S cval env phi rho(source_formerParameters np cv)values ==>
   source_framedTypeAt S cval env phi(source_consValues values rho)np tail`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r env cv=INR T` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUM_CTOR_PARAMETER_CHECKS];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho 0(cv_type cv)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN EXISTS_TAC `[]:kexpr list` THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `rho:num->V`;`cv_lparams cv`;`cv_type cv`]SOURCE_DECLARATION_CLOSED_GOOD) THEN
    ASM_REWRITE_TAC[GSat] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_DECLARATION_TYPE THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?fs rest. source_stripPis np(cv_type cv)=SOME(fs,rest)`
    (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_SUM_CTOR_PARAMETER_PARTS];ALL_TAC] THEN
  SUBGOAL_THEN `source_readFields 0(MAP source_fvarTypeD vars)=source_formerParameters np cv` ASSUME_TAC THENL
   [MP_TAC(SPECL[`np:num`;`cv_type cv`;`vars:kexpr list`;`tail:kexpr`;`fs:kexpr list`;`rest:kexpr`]
      SOURCE_PARAMETER_CONTEXT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];
      ASM_MESON_TAC[SOURCE_CTOR_PARAMETER_FIELDS]];ALL_TAC] THEN
  MP_TAC(SPECL[`np:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `cv_type cv`;`0`;`vars:kexpr list`;`tail:kexpr`;`values:V list`]SOURCE_OPENED_FRAMED_TYPE) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;
let source_sum_ctor_parameter_frame_theorems=["SOURCE_SUM_CTOR_PARAMETER_FRAME",SOURCE_SUM_CTOR_PARAMETER_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SUM CTOR PARAMETER FRAME VERIFIED] %s\n%!" name)source_sum_ctor_parameter_frame_theorems;;
