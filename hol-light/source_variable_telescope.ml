(* Specializing with source variables preserves exactly the number of
   leading Pi binders. Successful canonical opening therefore provides
   the original parameter and field telescope without a new shape premise. *)
open Con_leche;;
open Source_former_opening;;
open Source_ctor_parameter_exists;;
let SOURCE_INST1_VARIABLE_PI_COUNT = prove
 (`!e i ty k. LENGTH(FST(source_piBinders(source_inst1(EFVar i ty)k e)))=
   LENGTH(FST(source_piBinders e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_PI_BINDERS;FST;LENGTH] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_BINDERS;FST;LENGTH]) THEN ASM_MESON_TAC[]);;
let SOURCE_VARIABLE_INST_PIS_COUNT = prove
 (`!args e tail. ALL(\a. ?i ty. a=EFVar i ty)args /\ source_instPisWith args e=SOME tail ==>
   LENGTH args+LENGTH(FST(source_piBinders tail))=LENGTH(FST(source_piBinders e))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL;SOURCE_INST_PIS_WITH;injectivity "option";LENGTH;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[ALL;SOURCE_INST_PIS_WITH;distinctness "option"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_INST1_VARIABLE_PI_COUNT;SOURCE_PI_BINDERS;FST;LENGTH;ADD_CLAUSES;SUC_INJ]);;
let SOURCE_STRIP_PIS_COUNT = prove
 (`!n e fs body. source_stripPis n e=SOME(fs,body) ==>
   LENGTH(FST(source_piBinders e))=n+LENGTH(FST(source_piBinders body))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_STRIP_PIS;injectivity "option";PAIR_EQ;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`a1:kexpr`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`]) THEN
  ASM_REWRITE_TAC[PAIR;SOURCE_PI_BINDERS;FST;LENGTH;ADD_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[SUC_INJ]);;
let SOURCE_STRIP_PIS_EXISTS_COUNT = prove
 (`!n e. n<=LENGTH(FST(source_piBinders e)) ==> ?fs body. source_stripPis n e=SOME(fs,body)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_STRIP_PIS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;FST;LENGTH;LE;LE_SUC;NOT_SUC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a1:kexpr`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `body:kexpr` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`CONS(a0:kexpr)fs`;`body:kexpr`] THEN ASM_REWRITE_TAC[SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_VARIABLE_SPECIALIZED_TELESCOPE = prove
 (`!args e tail nf fs body.
   ALL(\a. ?i ty. a=EFVar i ty)args /\ source_instPisWith args e=SOME tail /\
   source_stripPis nf tail=SOME(fs,body) ==>
   ?ps raw fields result. source_stripPis(LENGTH args)e=SOME(ps,raw) /\
    source_stripPis nf raw=SOME(fields,result)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(args:kexpr list)+LENGTH(FST(source_piBinders tail))=LENGTH(FST(source_piBinders e))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_VARIABLE_INST_PIS_COUNT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?ps raw. source_stripPis(LENGTH(args:kexpr list))e=SOME(ps,raw)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STRIP_PIS_EXISTS_COUNT THEN ASM_MESON_TAC[LE_ADD];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ps:kexpr list`;`raw:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STRIP_PIS_EXISTS_COUNT THEN
  MP_TAC(SPECL[`LENGTH(args:kexpr list)`;`e:kexpr`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_COUNT) THEN
  MP_TAC(SPECL[`nf:num`;`tail:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_COUNT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[EQ_ADD_LCANCEL;LE_ADD]);;
let source_variable_telescope_theorems=[
 "SOURCE_INST1_VARIABLE_PI_COUNT",SOURCE_INST1_VARIABLE_PI_COUNT;
 "SOURCE_VARIABLE_INST_PIS_COUNT",SOURCE_VARIABLE_INST_PIS_COUNT;
 "SOURCE_STRIP_PIS_COUNT",SOURCE_STRIP_PIS_COUNT;
 "SOURCE_STRIP_PIS_EXISTS_COUNT",SOURCE_STRIP_PIS_EXISTS_COUNT;
 "SOURCE_VARIABLE_SPECIALIZED_TELESCOPE",SOURCE_VARIABLE_SPECIALIZED_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE VARIABLE TELESCOPE VERIFIED] %s\n%!" name)source_variable_telescope_theorems;;
