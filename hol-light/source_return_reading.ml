(* Closed index readings retain exactly the prior environment's values.
   This is the semantic bridge to the unchanged normalized-field carrier. *)
open Con_leche;;
open Source_crest_return_names;;
let SOURCE_RETURN_NAMES_READING = prove
 (`!support d body. source_nestResHead body /\ source_returnNames support 0 body ==>
   ALL(source_constsResolve support)(MAP(source_readAt d)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_RES_PI_RESULT];ALL_TAC] THEN
  REWRITE_TAC[ALL_MAP;o_DEF] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_constsResolve support(source_eraseFVarTys a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETURN_NAMES;SOURCE_DROP_ZERO;ALL_MEM];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT] THEN GEN_REWRITE_TAC RAND_CONV[GSYM SOURCE_ERASE_CLOSEN] THEN
  MATCH_MP_TAC SOURCE_RESOLVE_CLOSE THEN ASM_REWRITE_TAC[]);;
let SOURCE_INDEX_READING_RETAINED = prove
 (`!S cval env next out phi rho w args.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)args ==>
   source_indexValue S next out phi w rho args=source_indexValue S cval env phi w rho args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEX_VALUE] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_RETURN_INDEX_RETAINED = prove
 (`!S cval env next out phi rho w d body.
   source_retainedNames cval env next out /\ source_nestResHead body /\ source_returnNames env 0 body ==>
   source_indexValue S next out phi w rho(MAP(source_readAt d)(getAppArgs body))=
   source_indexValue S cval env phi w rho(MAP(source_readAt d)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INDEX_READING_RETAINED THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RETURN_NAMES_READING THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_RETURN_INDEX_RETAINED = prove
 (`!S cval env next out phi rho w d c lps np ni cv nf names ds holes crest m hi vars body.
   source_retainedNames cval env next out /\ source_ctorReturnChecked env c lps np ni cv nf /\ cv_lparams cv=lps /\
   source_boundVariables(APPEND ds holes) /\ LENGTH ds=np /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_findIndex c names=SOME m /\
   source_nestCrest names(MAP LParam lps)ds holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam lps)(cv_type cv))=SOME crest /\
   source_openPisAtFvars nf crest hi=SOME(vars,body) /\ source_nestResHead body ==>
   source_indexValue S next out phi w rho(MAP(source_readAt d)(getAppArgs body))=
   source_indexValue S cval env phi w rho(MAP(source_readAt d)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RETURN_INDEX_RETAINED THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CHECKED_CTOR_OPENED_NAMES THEN
  MAP_EVERY EXISTS_TAC[`c:kname`;`lps:kname list`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`;
    `names:kname list`;`ds:kexpr list`;`holes:kexpr list`;`crest:kexpr`;`m:num`;`hi:num`;`vars:kexpr list`] THEN
  ASM_REWRITE_TAC[]);;
let source_return_reading_theorems=[
 "SOURCE_RETURN_NAMES_READING",SOURCE_RETURN_NAMES_READING;
 "SOURCE_INDEX_READING_RETAINED",SOURCE_INDEX_READING_RETAINED;
 "SOURCE_RETURN_INDEX_RETAINED",SOURCE_RETURN_INDEX_RETAINED;
 "SOURCE_CHECKED_RETURN_INDEX_RETAINED",SOURCE_CHECKED_RETURN_INDEX_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RETURN READING VERIFIED] %s\n%!" name)source_return_reading_theorems;;
