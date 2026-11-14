(* Exact constructor return checks supply both raw telescope splits and
   the constant-headed residual; no new source guard is introduced. *)
open Con_leche;;
open Source_ctor_return_guards;;
open Source_result_parameter_syntax;;
let SOURCE_STRIP_PIS_SPLIT = prove
 (`!n m e whole body. source_stripPis(n+m)e=SOME(whole,body) ==>
   ?ps raw fs. source_stripPis n e=SOME(ps,raw) /\ source_stripPis m raw=SOME(fs,body)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC[`[]:kexpr list`;`e:kexpr`;`whole:kexpr list`] THEN ASM_REWRITE_TAC[SOURCE_STRIP_PIS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[ADD_CLAUSES;SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `SND(q:kexpr list#kexpr)=body` ASSUME_TAC THENL [ASM_MESON_TAC[PAIR_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `?ps raw fs. source_stripPis n a1=SOME(ps,raw) /\ source_stripPis m raw=SOME(fs,body)`
   (X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC))) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `FST(q:kexpr list#kexpr)` THEN ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`CONS(a0:kexpr)ps`;`raw:kexpr`;`fs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `(ps:kexpr list,raw:kexpr)` THEN ASM_REWRITE_TAC[FST;SND]);;
let SOURCE_CHECKED_RAW_RETURN_PARTS = prove
 (`!support name lps np ni cv nf. source_ctorReturnChecked support name lps np ni cv nf ==>
   ?ps raw fs body. source_stripPis np(cv_type cv)=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
    getAppFn body=EConst name(MAP LParam lps) /\ LENGTH(getAppArgs body)=np+ni /\
    source_take np(getAppArgs body)=source_structPsAt nf np`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN
  DISCH_THEN(X_CHOOSE_THEN `whole:kexpr list#kexpr`(X_CHOOSE_THEN `pvars:kexpr list`
   (X_CHOOSE_THEN `after:kexpr`(X_CHOOSE_THEN `xvars:kexpr list`(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`np:num`;`nf:num`;`cv_type cv`;`FST(whole:kexpr list#kexpr)`;`SND(whole:kexpr list#kexpr)`]
   SOURCE_STRIP_PIS_SPLIT) THEN ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`SND(whole:kexpr list#kexpr)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTOR_RESID_OK]);;
let source_checked_index_parts_theorems=[
 "SOURCE_STRIP_PIS_SPLIT",SOURCE_STRIP_PIS_SPLIT;
 "SOURCE_CHECKED_RAW_RETURN_PARTS",SOURCE_CHECKED_RAW_RETURN_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED INDEX PARTS VERIFIED] %s\n%!" name)source_checked_index_parts_theorems;;
