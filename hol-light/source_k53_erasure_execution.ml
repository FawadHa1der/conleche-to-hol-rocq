(* K.53 uses erased telescope comparisons and canonical parameter checking.
   Changing only annotations preserves its exact successful execution. *)
open Con_leche;;
open Source_target_k53_run;;
open Source_target_comparison_erasure;;
open Source_erased_strip;;
open Source_erased_return_shape;;
open Source_k53_leaf_arity;;
open Source_checked_return_prefix;;
open Source_class_fields;;
open Source_nest_syntax;;
open Source_rule_split;;
open Source_target_params;;
open Source_shift_bulk;;
open Source_return_names;;
let SOURCE_ERASED_NAMED_HEAD_SPINE = prove
 (`!a b n us. source_eraseFVarTys a=source_eraseFVarTys b /\ getAppFn a=EConst n us ==>
   getAppFn b=EConst n us /\ MAP source_eraseFVarTys(getAppArgs a)=MAP source_eraseFVarTys(getAppArgs b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ERASE_CONST_REFLECT THEN
    MP_TAC(AP_TERM `getAppFn`(ASSUME `source_eraseFVarTys a=source_eraseFVarTys b`)) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_APP_HEAD;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    MP_TAC(AP_TERM `getAppArgs`(ASSUME `source_eraseFVarTys a=source_eraseFVarTys b`)) THEN
    REWRITE_TAC[SOURCE_ERASE_APP_ARGS]]);;
let SOURCE_TARGET_K53_ERASED_RUN = prove
 (`!r env p tys mc tele major field tele' major' field'.
   MAP source_eraseFVarTys tele=MAP source_eraseFVarTys tele' /\
   source_eraseFVarTys major=source_eraseFVarTys major' /\
   source_eraseFVarTys field=source_eraseFVarTys field' /\
   source_targetK53 r env p tys mc tele major field=INR T ==>
   source_targetK53 r env p tys mc tele' major' field'=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
   `tele:kexpr list`;`major:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `leaf:kexpr`
   (X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `usW:klevel list`(X_CHOOSE_THEN `us:klevel list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `LENGTH(tele':kexpr list)=LENGTH(tele:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:kexpr list->num`(ASSUME `MAP source_eraseFVarTys tele=MAP source_eraseFVarTys tele'`)) THEN
    REWRITE_TAC[LENGTH_MAP] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`LENGTH(tele:kexpr list)`;`field:kexpr`;`field':kexpr`;`ds:kexpr list`;`leaf:kexpr`]
   SOURCE_STRIP_ERASED_EQ) THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds':kexpr list`(X_CHOOSE_THEN `leaf':kexpr` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`leaf:kexpr`;`leaf':kexpr`;`n:kname`;`usW:klevel list`]SOURCE_ERASED_NAMED_HEAD_SPINE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`major:kexpr`;`major':kexpr`;`n:kname`;`us:klevel list`]SOURCE_ERASED_NAMED_HEAD_SPINE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys ds'=MAP source_eraseFVarTys tele'` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(getAppArgs leaf')=LENGTH(getAppArgs major')` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:kexpr list->num`(ASSUME
     `MAP source_eraseFVarTys(getAppArgs leaf)=MAP source_eraseFVarTys(getAppArgs leaf')`)) THEN
    MP_TAC(AP_TERM `LENGTH:kexpr list->num`(ASSUME
     `MAP source_eraseFVarTys(getAppArgs major)=MAP source_eraseFVarTys(getAppArgs major')`)) THEN
    REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs leaf'))=
   MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs major'))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_DROP_MAP] THEN
    REWRITE_TAC[GSYM(ASSUME `MAP source_eraseFVarTys(getAppArgs leaf)=MAP source_eraseFVarTys(getAppArgs leaf')`);
     GSYM(ASSUME `MAP source_eraseFVarTys(getAppArgs major)=MAP source_eraseFVarTys(getAppArgs major')`)] THEN
    REWRITE_TAC[SOURCE_DROP_MAP] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf))=
   MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf'))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_TAKE_MAP] THEN AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nestOcc(source_memberNames p)0 0(mkAppN(EConst n usW)(source_take(source_majorNumParams mc)(getAppArgs leaf')))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nestOcc(source_memberNames p)0 0(mkAppN(EConst n usW)(source_take(source_majorNumParams mc)(getAppArgs leaf)))` THEN
    ONCE_REWRITE_TAC[GSYM SOURCE_NAMED_OCC_ERASE] THEN
    REWRITE_TAC[SOURCE_ERASE_MKAPPN;GSYM(ASSUME
     `MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf))=
      MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf'))`)];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetClassMatch r env p tys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)usW
   (source_take(source_majorNumParams mc)(getAppArgs leaf'))=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners mc`;
     `source_majorLevels mc`;`source_majorArgs mc`;`usW:klevel list`;
     `source_take(source_majorNumParams mc)(getAppArgs leaf)`;`source_take(source_majorNumParams mc)(getAppArgs leaf')`]
     SOURCE_TARGET_CLASS_ERASED_RIGHT) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[] THEN MESON_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_K53]);;
let source_k53_erasure_execution_theorems=[
 "SOURCE_ERASED_NAMED_HEAD_SPINE",SOURCE_ERASED_NAMED_HEAD_SPINE;
 "SOURCE_TARGET_K53_ERASED_RUN",SOURCE_TARGET_K53_ERASED_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 ERASURE EXECUTION VERIFIED] %s\n%!" name)source_k53_erasure_execution_theorems;;
