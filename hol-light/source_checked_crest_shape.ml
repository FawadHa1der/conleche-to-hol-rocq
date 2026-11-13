(* The accepted raw return guard determines the head and index arity of the
   actual canonical crest; annotations and self universe instances are exact. *)
open Con_leche;;
open Source_self_levels;;
open Source_erased_return_shape;;
let SOURCE_CHECKED_CTOR_PARAMETER_TAIL = prove
 (`!support c lps np ni cv nf. source_ctorReturnChecked support c lps np ni cv nf ==>
   ?pvars after. source_openPisAtFvars np(cv_type cv)0=SOME(pvars,after) /\
    source_returnPrefix np(source_piResult after)=SOME(c,MAP LParam lps) /\
    LENGTH(getAppArgs(source_piResult after))=np+ni`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`pvars:kexpr list`;`after:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN ASM_MESON_TAC[getAppFn;distinctness "kexpr"];ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `source_returnPrefix np(source_piResult body)=source_returnPrefix np(source_piResult after)`
      ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_OPEN_PIS_RETURN_PREFIX THEN
      MAP_EVERY EXISTS_TAC[`nf:num`;`np:num`;`xvars:kexpr list`] THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
    SUBGOAL_THEN `source_returnPrefix np body=SOME(c,MAP LParam lps)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_RETURN_PREFIX] THEN MATCH_MP_TAC SOURCE_PH_APP_OPENED_PARAMETERS THEN
      MAP_EVERY EXISTS_TAC[`cv_type cv`;`after:kexpr`] THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]];
    ASM_MESON_TAC[SOURCE_OPEN_PIS_RETURN_ARITY]]);;
let SOURCE_CLOSED_CREST_RETURN_SHAPE = prove
 (`!names us ds holes cty crest np ni c m pvars after.
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_openPisAtFvars np cty 0=SOME(pvars,after) /\
   source_returnPrefix np(source_piResult after)=SOME(c,us) /\
   LENGTH(getAppArgs(source_piResult after))=np+ni /\ source_findIndex c names=SOME m /\
   source_nestCrest names us ds holes cty=SOME crest ==>
   (?ty. getAppFn(source_piResult crest)=EFVar(np+m)ty) /\
   LENGTH(getAppArgs(source_piResult crest))=ni`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables pvars /\ LENGTH(pvars:kexpr list)=np /\
    source_instPisWith pvars cty=SOME after` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_OPEN_BINDINGS;SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_PIS_SPECIALIZE];ALL_TAC] THEN
  SUBGOAL_THEN `source_instPisWith(source_nestPhs np)cty=SOME(source_eraseFVarTys after)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CANONICAL_SPECIALIZED];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
    SOURCE_CREST_ERASED_CANONICAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `opened=source_eraseFVarTys after` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`source_eraseFVarTys(source_eraseFVarTys after)`;`np:num`;`c:kname`;`us:klevel list`;`names:kname list`;`m:num`]
    SOURCE_CANONICAL_TELESCOPE_RETURN) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_ERASE_PI_RESULT;SOURCE_ERASE_RETURN_PREFIX;SOURCE_ERASE_APP_ARGS;
    LENGTH_MAP;ADD_SUB2] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_ERASE_RETURN_SHAPE THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_CTOR_CREST_SHAPE = prove
 (`!support c lps np ni cv nf names ds holes crest m.
   source_ctorReturnChecked support c lps np ni cv nf /\ cv_lparams cv=lps /\
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_findIndex c names=SOME m /\
   source_nestCrest names(MAP LParam lps)ds holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv))=SOME crest ==>
   (?ty. getAppFn(source_piResult crest)=EFVar(np+m)ty) /\ LENGTH(getAppArgs(source_piResult crest))=ni`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`c:kname`;`lps:kname list`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`]
    SOURCE_CHECKED_CTOR_PARAMETER_TAIL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pvars:kexpr list`(X_CHOOSE_THEN `after:kexpr` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_CLOSED_CREST_RETURN_SHAPE THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`MAP LParam lps`;`ds:kexpr list`;`holes:kexpr list`;
    `cv_type cv`;`c:kname`;`pvars:kexpr list`;`after:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_INSTANTIATE_SELF]);;
let source_checked_crest_shape_theorems=[
 "SOURCE_CHECKED_CTOR_PARAMETER_TAIL",SOURCE_CHECKED_CTOR_PARAMETER_TAIL;
 "SOURCE_CLOSED_CREST_RETURN_SHAPE",SOURCE_CLOSED_CREST_RETURN_SHAPE;
 "SOURCE_CHECKED_CTOR_CREST_SHAPE",SOURCE_CHECKED_CTOR_CREST_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED CREST SHAPE VERIFIED] %s\n%!" name)source_checked_crest_shape_theorems;;
