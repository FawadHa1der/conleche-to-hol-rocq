(* Preserve exact retained field and result lists when extracting their
   prior-environment support from the actual normalized constructor record. *)
open Con_leche;;
open Source_accepted_recursive_support;;
let SOURCE_READ_CTOR_RESULTS_RESOLVES = prove
 (`!support d n e. source_constsResolve support e ==> ALL(source_constsResolve support)(source_readCtorResults d n e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_READ_CTOR_RESULTS;SOURCE_READ_CTOR_PARTS] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `parts:kexpr list#kexpr` ASSUME_TAC)(ISPEC `source_stripPis n(source_readAt d e)`(cases "option")) THEN
  ASM_REWRITE_TAC[SND;getAppArgs;ALL] THEN MATCH_MP_TAC SOURCE_RESOLVE_ARGS THEN
  ASM_MESON_TAC[SOURCE_RESOLVE_READ_AT;SOURCE_STRIP_PIS_RESOLVES;PAIR]);;
let SOURCE_RECORD_FIELDS_SUPPORT = prove
 (`!css outs support d. ALL2(ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr.
     source_constsResolve support(SND q)))css outs ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve support)(source_readCtorFields d(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr. source_constsResolve support(SND q))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. source_constsResolve support(SND q)` THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN MESON_TAC[SOURCE_READ_CTOR_FIELDS_RESOLVES]);;
let SOURCE_RECORD_RESULTS_SUPPORT = prove
 (`!css outs support d. ALL2(ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr.
     source_constsResolve support(SND q)))css outs ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve support)(source_readCtorResults d(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr. source_constsResolve support(SND q))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. source_constsResolve support(SND q)` THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN MESON_TAC[SOURCE_READ_CTOR_RESULTS_RESOLVES]);;
let source_recursive_reading_support_theorems=[
 "SOURCE_READ_CTOR_RESULTS_RESOLVES",SOURCE_READ_CTOR_RESULTS_RESOLVES;
 "SOURCE_RECORD_FIELDS_SUPPORT",SOURCE_RECORD_FIELDS_SUPPORT;
 "SOURCE_RECORD_RESULTS_SUPPORT",SOURCE_RECORD_RESULTS_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE READING SUPPORT VERIFIED] %s\n%!" name)source_recursive_reading_support_theorems;;
