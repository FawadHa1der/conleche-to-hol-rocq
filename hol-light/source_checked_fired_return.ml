(* Actual residual computation preserves the checked member head, exact
   result arity, and runtime parameter vector from the original declaration. *)
open Con_leche;;
open Source_instantiated_return_parts;;
open Source_residual_parameter_values;;
let SOURCE_RESIDUAL_CONSTANT_HEAD = prove
 (`!cty np ps raw nf fs body args residual name us.
   source_stripPis np cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   LENGTH args=np+nf /\ source_piResidual args cty=SOME residual /\ getAppFn body=EConst name us ==>
   getAppFn residual=EConst name us /\ LENGTH(getAppArgs residual)=LENGTH(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(APPEND(ps:kexpr list)fs)=LENGTH(args:kexpr list) /\
    source_mkPis(APPEND ps fs)body=cty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD;SOURCE_MK_PIS_APPEND;LENGTH_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_specializeFields args []=[]` ASSUME_TAC THENL
   [MP_TAC(SPECL[`args:kexpr list`;`[]:kexpr list`]SOURCE_SPECIALIZE_FIELDS_LENGTH) THEN
    REWRITE_TAC[LENGTH;LENGTH_EQ_NIL];ALL_TAC] THEN
  SUBGOAL_THEN `residual=source_specializeResult args 0 body` ASSUME_TAC THENL
   [MP_TAC(SPECL[`args:kexpr list`;`APPEND(ps:kexpr list)fs`;`[]:kexpr list`;`body:kexpr`;`residual:kexpr`]
      SOURCE_SPECIALIZED_TELESCOPE_SYNTAX) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_PI_RESIDUAL_INST_PIS;SOURCE_MK_PIS;LENGTH;SOURCE_SPECIALIZE_FIELDS];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`body:kexpr`;`0`;`name:kname`;`us:klevel list`]
    SOURCE_SPECIALIZED_CONSTANT_HEAD_ARGS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_MAP]);;
let SOURCE_CHECKED_FIRED_RETURN = prove
 (`!support name np ni cv nf us args residual d S cval env phi rho.
   source_ctorReturnChecked support name(cv_lparams cv)np ni cv nf /\
   source_closedWithParams(cv_lparams cv)(cv_type cv) /\ source_nameNodup(cv_lparams cv) /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH args=np+nf /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_piResidual args(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME residual ==>
   getAppFn residual=EConst name us /\ LENGTH(getAppArgs residual)=np+ni /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np(getAppArgs residual))=
    MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
    SOURCE_INSTANTIATED_RAW_RETURN_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
    (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=0 /\
    source_bvarBound(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`np:num`;`ps:kexpr list`;`raw:kexpr`;
    `nf:num`;`fs:kexpr list`;`body:kexpr`;`args:kexpr list`;`residual:kexpr`;`name:kname`;`us:klevel list`]
    SOURCE_RESIDUAL_CONSTANT_HEAD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RESIDUAL_RAW_PARAMETER_VALUES THEN
  MAP_EVERY EXISTS_TAC[`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`ps:kexpr list`;`raw:kexpr`;
    `nf:num`;`fs:kexpr list`;`body:kexpr`;`name:kname`;`us:klevel list`] THEN
  ASM_REWRITE_TAC[]);;
let source_checked_fired_return_theorems=["SOURCE_RESIDUAL_CONSTANT_HEAD",SOURCE_RESIDUAL_CONSTANT_HEAD;
 "SOURCE_CHECKED_FIRED_RETURN",SOURCE_CHECKED_FIRED_RETURN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED FIRED RETURN VERIFIED] %s\n%!" name)source_checked_fired_return_theorems;;
