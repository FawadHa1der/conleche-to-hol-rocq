(* Actual accepted return checks construct the canonical residual and its
   exact matched parameter prefix before any semantic index argument. *)
open Con_leche;;
open Source_checked_index_parts;;
open Source_field_parameter_values;;
open Source_checked_return_prefix;;
open Source_erased_return_shape;;
open Source_canonical_parameters;;
open Source_open_bindings;;
open Source_literal_formers;;
let SOURCE_CHECKED_CANONICAL_INDEX_PARTS = prove
 (`!support name lps np ni cv nf.
   source_ctorReturnChecked support name lps np ni cv nf /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 ==>
   ?ps raw fs body canonical cfs result.
    source_stripPis np(cv_type cv)=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
    getAppFn body=EConst name(MAP LParam lps) /\
    source_instPisWith(source_nestPhs np)(cv_type cv)=SOME canonical /\
    source_stripPis nf canonical=SOME(cfs,result) /\
    getAppFn result=EConst name(MAP LParam lps) /\ source_returnPrefix np result=SOME(name,MAP LParam lps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`lps:kname list`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`]
   SOURCE_CHECKED_RAW_RETURN_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
   (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`lps:kname list`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`]
   SOURCE_CHECKED_CTOR_SPECIALIZED_PREFIX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pvars:kexpr list`(X_CHOOSE_THEN `after:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_boundVariables pvars /\ LENGTH(pvars:kexpr list)=np /\
    source_instPisWith pvars(cv_type cv)=SOME after` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_OPEN_BINDINGS;SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_PIS_SPECIALIZE];ALL_TAC] THEN
  SUBGOAL_THEN `source_instPisWith(source_nestPhs np)(cv_type cv)=SOME(source_eraseFVarTys after)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CANONICAL_SPECIALIZED];ALL_TAC] THEN
  MP_TAC(SPECL[`np:num`;`cv_type cv`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  MP_TAC(SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `source_mkPis ps(source_mkPis fs body)=cv_type cv` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_nestPhs np`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`source_eraseFVarTys after`]
   SOURCE_SPECIALIZED_TELESCOPE_SYNTAX) THEN
  ASM_REWRITE_TAC[SOURCE_NEST_PHS;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  REWRITE_TAC[GSYM SOURCE_NEST_PHS] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL[`source_nestPhs np`;`body:kexpr`;`nf:num`;`name:kname`;`MAP LParam lps`]
   SOURCE_SPECIALIZED_CONSTANT_HEAD_ARGS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_piResult(source_specializeResult(source_nestPhs np)nf body)=
    source_specializeResult(source_nestPhs np)nf body` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN ASM_MESON_TAC[getAppFn;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_piResult(source_eraseFVarTys after)=source_specializeResult(source_nestPhs np)nf body` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_PI_RESULT_MK_PIS];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;`source_eraseFVarTys after`;
   `source_specializeFields(source_nestPhs np)fs`;`source_specializeResult(source_nestPhs np)nf body`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`source_specializeFields(source_nestPhs np)fs`;`source_specializeResult(source_nestPhs np)nf body`]
     SOURCE_STRIP_MK_PIS) THEN ASM_REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS_LENGTH];
    ASM_MESON_TAC[SOURCE_ERASE_RETURN_PREFIX;SOURCE_ERASE_PI_RESULT]]);;
let source_checked_canonical_indices_theorems=[
 "SOURCE_CHECKED_CANONICAL_INDEX_PARTS",SOURCE_CHECKED_CANONICAL_INDEX_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CANONICAL INDICES VERIFIED] %s\n%!" name)source_checked_canonical_indices_theorems;;
