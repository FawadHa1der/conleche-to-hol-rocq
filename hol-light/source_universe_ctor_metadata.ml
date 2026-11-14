(* The actual return guard constructs all constructor metadata at every
   checked universe instance; no canonical-strip or prefix oracle is used. *)
open Con_leche;;
open Source_checked_canonical_indices;;
open Source_universe_telescope;;
open Source_universe_return_prefix;;
open Source_universe_parameters;;
let SOURCE_INSTANTIATED_CTOR_INDEX_PARTS = prove
 (`!support name np ni cv nf us.
   source_ctorReturnChecked support name(cv_lparams cv)np ni cv nf /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_nameNodup(cv_lparams cv) /\ LENGTH us=LENGTH(cv_lparams cv) ==>
   ?ps raw fs body canonical cfs result.
    source_stripPis np(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(ps,raw) /\
    source_stripPis nf raw=SOME(fs,body) /\ getAppFn body=EConst name us /\
    source_instPisWith(source_nestPhs np)(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canonical /\
    source_stripPis nf canonical=SOME(cfs,result) /\
    getAppFn result=EConst name us /\ source_returnPrefix np result=SOME(name,us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`cv_lparams cv`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`]
   SOURCE_CHECKED_CANONICAL_INDEX_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
   (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `canonical:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`
    (X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `MAP(uc_subst(cv_lparams cv)us)(MAP LParam(cv_lparams cv))=us` ASSUME_TAC THENL
   [MATCH_MP_TAC UC_SUBST_PARAMETER_VECTOR THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY(fun th -> MP_TAC th THEN ASM_REWRITE_TAC[SOURCE_LEVELS_NEST_PHS] THEN DISCH_TAC)
   [SPECL[`np:num`;`cv_type cv`;`ps:kexpr list`;`raw:kexpr`;`cv_lparams cv`;`us:klevel list`]SOURCE_LEVELS_STRIP_PIS;
    SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;`cv_lparams cv`;`us:klevel list`]SOURCE_LEVELS_STRIP_PIS;
    SPECL[`source_nestPhs np`;`cv_type cv`;`canonical:kexpr`;`cv_lparams cv`;`us:klevel list`]SOURCE_LEVELS_INST_PIS;
    SPECL[`nf:num`;`canonical:kexpr`;`cfs:kexpr list`;`result:kexpr`;`cv_lparams cv`;`us:klevel list`]SOURCE_LEVELS_STRIP_PIS;
    SPECL[`np:num`;`result:kexpr`;`name:kname`;`MAP LParam(cv_lparams cv)`;`cv_lparams cv`;`us:klevel list`]SOURCE_LEVELS_RETURN_PREFIX] THEN
  MAP_EVERY EXISTS_TAC[`MAP(source_instantiateLevels(cv_lparams cv)us)ps`;
   `source_instantiateLevels(cv_lparams cv)us raw`;`MAP(source_instantiateLevels(cv_lparams cv)us)fs`;
   `source_instantiateLevels(cv_lparams cv)us body`;`source_instantiateLevels(cv_lparams cv)us canonical`;
   `MAP(source_instantiateLevels(cv_lparams cv)us)cfs`;`source_instantiateLevels(cv_lparams cv)us result`] THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_APP_PARTS;SOURCE_INSTANTIATELEVELS]);;
let source_universe_ctor_metadata_theorems=[
 "SOURCE_INSTANTIATED_CTOR_INDEX_PARTS",SOURCE_INSTANTIATED_CTOR_INDEX_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE UNIVERSE CTOR METADATA VERIFIED] %s\n%!" name)source_universe_ctor_metadata_theorems;;
