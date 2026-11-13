(* Reading and closing preserve the number of explicit telescope binders.
   These facts recover stored field counts without a semantic inhabitance
   assumption on the parameter context. *)
open Con_leche;;
open Source_ctor_parameter_parts;;
let SOURCE_STRIP_CLOSE_EXISTS = prove
 (`!n e fs body d k. source_stripPis n e=SOME(fs,body) ==>
   ?xs rest. source_stripPis n(source_closeN d k e)=SOME(xs,rest)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_STRIP_PIS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `parts:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?xs rest. source_stripPis n(source_closeN d(SUC k)a1)=SOME(xs,rest)`
    (X_CHOOSE_THEN `xs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`CONS(source_closeN d k a0)xs`;`rest:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_CLOSEN;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_STRIP_ABSTRACT_EXISTS = prove
 (`!n e fs body i k. source_stripPis n e=SOME(fs,body) ==>
   ?xs rest. source_stripPis n(source_abstract1 i k e)=SOME(xs,rest)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_STRIP_PIS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `parts:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?xs rest. source_stripPis n(source_abstract1 i(SUC k)a1)=SOME(xs,rest)`
    (X_CHOOSE_THEN `xs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`CONS(source_abstract1 i k a0)xs`;`rest:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_CLOSE_TELESCOPE_PARTS = prove
 (`!ds i body. ?fs rest. source_stripPis(LENGTH ds)(source_closeTelescope ds i body)=SOME(fs,rest)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;SOURCE_STRIP_PIS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC i`;`body:kexpr`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`LENGTH(t:kexpr list)`;`source_closeTelescope t(SUC i)body`;`fs:kexpr list`;`rest:kexpr`;`i:num`;`0`]
    SOURCE_STRIP_ABSTRACT_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:kexpr list`(X_CHOOSE_THEN `tail:kexpr` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`CONS(h:kexpr)xs`;`tail:kexpr`] THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_CLOSE_TELESCOPE;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_READ_CLOSED_CTOR_COUNT = prove
 (`!ds hi body d. LENGTH(source_readCtorFields d(LENGTH ds)(source_closeTelescope ds hi body))=LENGTH ds`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`ds:kexpr list`;`hi:num`;`body:kexpr`]SOURCE_CLOSE_TELESCOPE_PARTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`LENGTH(ds:kexpr list)`;`source_closeTelescope ds hi body`;`fs:kexpr list`;`rest:kexpr`;`d:num`;`0`]
    SOURCE_STRIP_CLOSE_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:kexpr list`(X_CHOOSE_THEN `tail:kexpr` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_PARTS;SOURCE_READ_AT;FST] THEN
  ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD]);;
let SOURCE_CTOR_PARAMETER_COUNT = prove
 (`!np cv fs rest. source_stripPis np(cv_type cv)=SOME(fs,rest) ==>
   LENGTH(source_formerParameters np cv)=np`,
  MESON_TAC[SOURCE_CTOR_PARAMETER_FIELDS;SOURCE_STRIP_PIS_REBUILD]);;
let source_ctor_telescope_counts_theorems=[
 "SOURCE_STRIP_CLOSE_EXISTS",SOURCE_STRIP_CLOSE_EXISTS;
 "SOURCE_STRIP_ABSTRACT_EXISTS",SOURCE_STRIP_ABSTRACT_EXISTS;
 "SOURCE_CLOSE_TELESCOPE_PARTS",SOURCE_CLOSE_TELESCOPE_PARTS;
 "SOURCE_READ_CLOSED_CTOR_COUNT",SOURCE_READ_CLOSED_CTOR_COUNT;
 "SOURCE_CTOR_PARAMETER_COUNT",SOURCE_CTOR_PARAMETER_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR TELESCOPE COUNTS VERIFIED] %s\n%!" name)source_ctor_telescope_counts_theorems;;
