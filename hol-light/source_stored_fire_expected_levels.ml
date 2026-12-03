(* The levels inspected by the actual firing guard are precisely the
   stored target constructor levels after runtime substitution, for both
   own and nested rules. No successful universe-comparison premise is used. *)
open Con_leche;;
open Source_rec_store;;
open Source_stored_rule_origins;;
open Source_iota;;
open Source_class_stored_telescope;;
open Source_fire_runtime_levels;;
let SOURCE_STORED_FIRE_EXPECTED_LEVELS = prove
 (`!find cv rp major rhss rl us ctor args.
   MEM rl(source_tgtStoredRules find cv rp major rhss) ==>
   FST(source_recFireComparands rl(cv_lparams cv)us(cv_lparams ctor)args rp)=
    MAP(uc_subst(cv_lparams cv)us)(source_targetCtorLevels major ctor)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`major:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`]SOURCE_STORED_RULES_MEMBER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `ca:constant_val#num`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[rr_fire;SOURCE_TARGET_CTOR_LEVELS] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;rr_fire;SOURCE_AUX_RULE_FIRE;FST;GSYM MAP_o;o_DEF]);;
let SOURCE_STORED_FIRE_EXPECTED_VALUATION = prove
 (`!find cv rp major rhss rl us ctor args phi.
   MEM rl(source_tgtStoredRules find cv rp major rhss) /\
   ALL(source_levelParams(cv_lparams cv))(source_targetCtorLevels major ctor) /\
   LENGTH us=LENGTH(cv_lparams cv) ==>
   Level_substFn phi(cv_lparams ctor)
    (FST(source_recFireComparands rl(cv_lparams cv)us(cv_lparams ctor)args rp))=
   Level_substFn(Level_substFn phi(cv_lparams cv)us)(cv_lparams ctor)(source_targetCtorLevels major ctor)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MATCH_MP(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`major:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`;`us:klevel list`;`ctor:constant_val`;`args:kexpr list`]SOURCE_STORED_FIRE_EXPECTED_LEVELS)
    (ASSUME `MEM rl(source_tgtStoredRules find cv rp major rhss)`)] THEN
  MATCH_MP_TAC SOURCE_RUNTIME_LEVEL_COMPOSITION THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_fire_expected_levels_theorems=[
 "SOURCE_STORED_FIRE_EXPECTED_LEVELS",SOURCE_STORED_FIRE_EXPECTED_LEVELS;
 "SOURCE_STORED_FIRE_EXPECTED_VALUATION",SOURCE_STORED_FIRE_EXPECTED_VALUATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FIRE EXPECTED LEVELS VERIFIED] %s\n%!" name)source_stored_fire_expected_levels_theorems;;
