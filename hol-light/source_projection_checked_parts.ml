(* The actual constructor run supplies every raw/opened telescope witness
   used by projection typing, including its exact recorded field sorts. *)
open Con_leche;;
open Source_block_telescope;;
open Source_former_parameters;;
open Source_ctor_return_guards;;
open Source_sum_ctor_field_checks;;
open Source_block_shape;;
open Source_block_constructors;;
let SOURCE_SUM_CTOR_PROJECTION_PARTS = prove
 (`!r support env t lps np ni s prop large cv nf cvTa checked.
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked ==>
   ?ps fs result pvs tail fvs body.
    cv_type cv=source_mkPis(APPEND ps fs)result /\ LENGTH(ps:kexpr list)=np /\ LENGTH(fs:kexpr list)=nf /\
    source_openPisAtFvars np(cv_type cv)0=SOME(pvs,tail) /\
    source_openPisAtFvars nf tail np=SOME(fvs,body) /\
    source_checkStructFieldSortsI r env prop large s np fvs(source_drop np(getAppArgs body))nf=INR(SND checked)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_ctorReturnChecked support t lps np ni cv nf` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_SUM_CTOR_RETURN_CHECKED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`s:klevel`;`prop:bool`;`large:bool`;`cvTa:constant_val`;
      `checked:constant_val#klevel list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN
  DISCH_THEN(X_CHOOSE_THEN `raw:kexpr list#kexpr`(X_CHOOSE_THEN `pvs:kexpr list`(X_CHOOSE_THEN `tail:kexpr`
    (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `source_stripPis(np+nf)(cv_type cv)=SOME(FST raw,SND raw)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  MP_TAC(SPECL[`np+nf`;`cv_type cv`;`FST(raw:kexpr list#kexpr)`;`SND(raw:kexpr list#kexpr)`]
    SOURCE_STRIP_PIS_REBUILD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`source_take np(FST(raw:kexpr list#kexpr))`;`source_drop np(FST(raw:kexpr list#kexpr))`;
    `SND(raw:kexpr list#kexpr)`;`pvs:kexpr list`;`tail:kexpr`;`fvs:kexpr list`;`body:kexpr`] THEN
  ASM_SIMP_TAC[SOURCE_TAKE_DROP;SOURCE_TAKE_LENGTH_EQ;LE_ADD;SOURCE_DROP_LENGTH;ADD_SUB2] THEN
  MATCH_MP_TAC SOURCE_SUM_CTOR_FIELD_CHECKS THEN
  MAP_EVERY EXISTS_TAC[`support:kenv`;`t:kname`;`lps:kname list`;`ni:num`;`cv:constant_val`;`cvTa:constant_val`;
    `pvs:kexpr list`;`tail:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_projection_checked_parts_theorems=[
 "SOURCE_SUM_CTOR_PROJECTION_PARTS",SOURCE_SUM_CTOR_PROJECTION_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION CHECKED PARTS VERIFIED] %s\n%!" name)source_projection_checked_parts_theorems;;
