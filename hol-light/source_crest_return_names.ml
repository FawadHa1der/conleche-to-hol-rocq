(* Actual accepted crests retain only prior-supported return indices. This
   uses the checker guard and exact canonical opening, not a model premise. *)
open Con_leche;;
open Source_canonical_return_names;;
let SOURCE_CLOSED_CREST_RETURN_NAMES = prove
 (`!support names us ds holes cty crest np c m pvars after.
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_openPisAtFvars np cty 0=SOME(pvars,after) /\
   source_returnPrefix np(source_piResult after)=SOME(c,us) /\ source_returnNames support np after /\
   source_findIndex c names=SOME m /\ source_nestCrest names us ds holes cty=SOME crest ==>
   source_returnNames support 0 crest`,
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
  SUBGOAL_THEN `source_returnNames support 0(source_eraseFVarTys crest)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CANONICAL_RETURN_NAMES THEN
    MAP_EVERY EXISTS_TAC[`c:kname`;`m:num`] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_ERASE_PI_RESULT;SOURCE_ERASE_RETURN_PREFIX;SOURCE_RETURN_NAMES_ERASE];
    REWRITE_TAC[SOURCE_RETURN_NAMES_ERASE]]);;
let SOURCE_CHECKED_CTOR_CREST_NAMES = prove
 (`!support c lps np ni cv nf names ds holes crest m.
   source_ctorReturnChecked support c lps np ni cv nf /\ cv_lparams cv=lps /\
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_findIndex c names=SOME m /\
   source_nestCrest names(MAP LParam lps)ds holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv))=SOME crest ==>
   source_returnNames support 0 crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`c:kname`;`lps:kname list`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`]
    SOURCE_CHECKED_CTOR_PARAMETER_TAIL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pvars:kexpr list`(X_CHOOSE_THEN `after:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_returnNames support np after` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_CTOR_RETURN_NAMES;injectivity "option";PAIR_EQ];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLOSED_CREST_RETURN_NAMES THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`MAP LParam lps`;`ds:kexpr list`;`holes:kexpr list`;
    `cv_type cv`;`np:num`;`c:kname`;`m:num`;`pvars:kexpr list`;`after:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_INSTANTIATE_SELF]);;
let SOURCE_CHECKED_CTOR_OPENED_NAMES = prove
 (`!support c lps np ni cv nf names ds holes crest m hi vars body.
   source_ctorReturnChecked support c lps np ni cv nf /\ cv_lparams cv=lps /\
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_findIndex c names=SOME m /\
   source_nestCrest names(MAP LParam lps)ds holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv))=SOME crest /\
   source_openPisAtFvars nf crest hi=SOME(vars,body) ==>
   source_returnNames support 0 body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_returnNames support 0 crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_CTOR_CREST_NAMES THEN
    MAP_EVERY EXISTS_TAC[`c:kname`;`lps:kname list`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`;
      `names:kname list`;`ds:kexpr list`;`holes:kexpr list`;`m:num`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_OPEN_PIS_RETURN_NAMES]]);;
let source_crest_return_names_theorems=[
 "SOURCE_CLOSED_CREST_RETURN_NAMES",SOURCE_CLOSED_CREST_RETURN_NAMES;
 "SOURCE_CHECKED_CTOR_CREST_NAMES",SOURCE_CHECKED_CTOR_CREST_NAMES;
 "SOURCE_CHECKED_CTOR_OPENED_NAMES",SOURCE_CHECKED_CTOR_OPENED_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST RETURN NAMES VERIFIED] %s\n%!" name)source_crest_return_names_theorems;;
