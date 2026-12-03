(* Actual constructor openings and domain extraction retain the historical
   support of their declared and normalized source types. No recursor
   signature support is assumed. *)
open Con_leche;;
open Source_class_generate;;
open Source_block_shape;;
open Source_resolution_context;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
open Source_nest_context;;
let SOURCE_TARGET_PI_DOMS_WITH_RESOLVED = prove
 (`!fvs e env ds. ALL(source_constsResolve env)fvs /\ source_constsResolve env e /\
   source_targetPiDomsWith fvs e=SOME ds ==> ALL(source_constsResolve env)ds`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;distinctness "option";SOURCE_OPTION_MAP_SOME;ALL;SOURCE_CONSTS_RESOLVE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve env(source_inst1 h 0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL] THEN
  MATCH_MP_TAC(SPECL[`source_inst1 (h:kexpr) 0 a1`;`env:kenv`](ASSUME
   `!e env ds. ALL(source_constsResolve env)(t:kexpr list) /\ source_constsResolve env e /\
    source_targetPiDomsWith t e=SOME ds ==> ALL(source_constsResolve env)ds`)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_GENERATED_OPENED_FIELDS_RESOLVED = prove
 (`!g x env fvs tail ws i.
   source_constsResolve env(source_ctorDeclared x) /\ source_constsResolve env(source_ctorWalked x) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,tail) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws ==>
   source_constsResolve env(source_getDefault ws i(EBVar 0)) /\
   source_constsResolve env(source_getDefault fvs i(EBVar 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_ctorNumFields x`;`source_ctorDeclared x`;`env:kenv`;`LENGTH(source_genPrefix g)`;
   `fvs:kexpr list`;`tail:kexpr`]SOURCE_OPEN_PIS_RESOLVES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(ws:kexpr list)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_PI_DOMS_WITH_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`source_ctorWalked x`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
     [MP_TAC(SPEC `i:num`(REWRITE_RULE[GSYM ALL_EL](ASSUME `ALL(source_constsResolve env)(ws:kexpr list)`))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];REWRITE_TAC[SOURCE_CONSTS_RESOLVE]];
    REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
     [MP_TAC(SPEC `i:num`(REWRITE_RULE[GSYM ALL_EL](ASSUME `ALL(source_constsResolve env)(fvs:kexpr list)`))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];REWRITE_TAC[SOURCE_CONSTS_RESOLVE]]]);;
let source_generated_field_resolution_theorems=[
 "SOURCE_TARGET_PI_DOMS_WITH_RESOLVED",SOURCE_TARGET_PI_DOMS_WITH_RESOLVED;
 "SOURCE_GENERATED_OPENED_FIELDS_RESOLVED",SOURCE_GENERATED_OPENED_FIELDS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED FIELD RESOLUTION VERIFIED] %s\n%!" name)source_generated_field_resolution_theorems;;
