(* The retained raw return check supplies exact member, argument count,
   and original parameter positions at every actual universe instance. *)
open Con_leche;;
open Source_checked_index_parts;;
open Source_universe_ctor_metadata;;
let SOURCE_LEVELS_STRUCT_PS = prove
 (`!ks us off np. MAP(source_instantiateLevels ks us)(source_structPsAt off np)=source_structPsAt off np`,
  REWRITE_TAC[SOURCE_STRUCT_PS;GSYM MAP_o;o_DEF;SOURCE_INSTANTIATELEVELS]);;
let SOURCE_INSTANTIATED_RAW_RETURN_PARTS = prove
 (`!support name np ni cv nf us.
   source_ctorReturnChecked support name(cv_lparams cv)np ni cv nf /\
   source_nameNodup(cv_lparams cv) /\ LENGTH us=LENGTH(cv_lparams cv) ==>
   ?ps raw fs body.
    source_stripPis np(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(ps,raw) /\
    source_stripPis nf raw=SOME(fs,body) /\ getAppFn body=EConst name us /\
    LENGTH(getAppArgs body)=np+ni /\ source_take np(getAppArgs body)=source_structPsAt nf np`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`cv_lparams cv`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`]
    SOURCE_CHECKED_RAW_RETURN_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
    (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MAP(uc_subst(cv_lparams cv)us)(MAP LParam(cv_lparams cv))=us` ASSUME_TAC THENL
   [MATCH_MP_TAC UC_SUBST_PARAMETER_VECTOR THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`MAP(source_instantiateLevels(cv_lparams cv)us)ps`;
    `source_instantiateLevels(cv_lparams cv)us raw`;`MAP(source_instantiateLevels(cv_lparams cv)us)fs`;
    `source_instantiateLevels(cv_lparams cv)us body`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LEVELS_STRIP_PIS THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_LEVELS_STRIP_PIS THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[SOURCE_LEVELS_APP_PARTS;SOURCE_INSTANTIATELEVELS];
    ASM_REWRITE_TAC[SOURCE_LEVELS_APP_PARTS;LENGTH_MAP];
    ASM_REWRITE_TAC[SOURCE_LEVELS_APP_PARTS;SOURCE_TAKE_MAP;SOURCE_LEVELS_STRUCT_PS]]);;
let source_instantiated_return_parts_theorems=["SOURCE_LEVELS_STRUCT_PS",SOURCE_LEVELS_STRUCT_PS;
 "SOURCE_INSTANTIATED_RAW_RETURN_PARTS",SOURCE_INSTANTIATED_RAW_RETURN_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTANTIATED RETURN PARTS VERIFIED] %s\n%!" name)source_instantiated_return_parts_theorems;;
