(* Actual guarded universe checking identifies the constructor valuation
   and enforces its arity for both own and nested generated rules. *)
open Con_leche;;
open Source_fire_runtime_levels;;
open Source_stored_fire_expected_levels;;
open Source_iota;;
let SOURCE_STORED_CASE3_LEVELS = prove
 (`!phi mode r env d cv mI rp rl ctor us usj args margs cmp find major rhss.
   MEM rl(source_tgtStoredRules find cv rp major rhss) /\
   source_targetCtorLevels major ctor=source_majorLevels major /\
   ALL(source_levelParams(cv_lparams cv))(source_majorLevels major) /\ LENGTH us=LENGTH(cv_lparams cv) /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams ctor)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl ctor(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl ctor us usj args margs=INR T ==>
   Level_substFn phi(cv_lparams ctor)usj=
    Level_substFn(Level_substFn phi(cv_lparams cv)us)(cv_lparams ctor)(source_majorLevels major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`ctor:constant_val`,`cvj:constant_val`;`rp:num`,`rP:num`])
    (fst(strip_forall(concl SOURCE_FIRE_CASE3_LEVELS))))SOURCE_FIRE_CASE3_LEVELS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`major:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`;`us:klevel list`;`ctor:constant_val`;`args:kexpr list`;`phi:kname->num`]SOURCE_STORED_FIRE_EXPECTED_VALUATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let SOURCE_STORED_CASE3_LEVEL_ARITY = prove
 (`!mode r env d cv mI rp rl ctor us usj args margs cmp find major rhss.
   MEM rl(source_tgtStoredRules find cv rp major rhss) /\
   source_targetCtorLevels major ctor=source_majorLevels major /\
   LENGTH(source_majorLevels major)=LENGTH(cv_lparams ctor) /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams ctor)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl ctor(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl ctor us usj args margs=INR T ==>
   LENGTH usj=LENGTH(cv_lparams ctor)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`ctor:constant_val`,`cvj:constant_val`;`rp:num`,`rP:num`])
    (fst(strip_forall(concl SOURCE_FIRE_CHECK_CASE3_SUCCESS))))SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPEC `\p:kname. 0`(MATCH_MP Level_compare.UC_EQUIVLIST_SOUND(ASSUME `uc_equivList usj(FST(cmp:klevel list#kexpr list))=SOME T`))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN REWRITE_TAC[LENGTH_MAP] THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`major:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`;`us:klevel list`;`ctor:constant_val`;`args:kexpr list`]SOURCE_STORED_FIRE_EXPECTED_LEVELS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[LENGTH_MAP]]);;
let source_stored_case3_levels_theorems=[
 "SOURCE_STORED_CASE3_LEVELS",SOURCE_STORED_CASE3_LEVELS;
 "SOURCE_STORED_CASE3_LEVEL_ARITY",SOURCE_STORED_CASE3_LEVEL_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CASE3 LEVELS VERIFIED] %s\n%!" name)source_stored_case3_levels_theorems;;
