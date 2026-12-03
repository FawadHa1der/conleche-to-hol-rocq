(* The executed universe comparison identifies the constructor valuation
   with the generated major valuation after the actual runtime levels. *)
open Con_leche;;
open Source_parameters;;
open Source_ctor_universe_values;;
open Source_iota;;
open Source_rec_store;;
let SOURCE_RUNTIME_LEVEL_COMPOSITION = prove
 (`!phi ks us ls vs. ALL(source_levelParams ks)vs /\ LENGTH us=LENGTH ks ==>
   Level_substFn phi ls(MAP(uc_subst ks us)vs)=
    Level_substFn(Level_substFn phi ks us)ls vs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LEVEL_SUBSTFN_COMP_EQ] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SOURCE_LEVELS_MAP_LEGACY THEN ASM_REWRITE_TAC[]);;
let SOURCE_FIRE_CASE3_LEVELS = prove
 (`!phi mode r env d cv mI rP rl cvj us usj args margs cmp.
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rP rl cvj us usj args margs=INR T ==>
   Level_substFn phi(cv_lparams cvj)usj=Level_substFn phi(cv_lparams cvj)(FST cmp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CHECK_CASE3_SUCCESS)))SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_EQUIV_SUBST_FUNCTION THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_STORED_NESTED_FIRE_LEVELS = prove
 (`!phi mode r env d cv mI rp rl cvj us usj args margs cmp find m rhss.
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\
   ALL(source_levelParams(cv_lparams cv))(source_majorLevels m) /\ LENGTH us=LENGTH(cv_lparams cv) /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl cvj us usj args margs=INR T ==>
   Level_substFn phi(cv_lparams cvj)usj=
    Level_substFn(Level_substFn phi(cv_lparams cv)us)(cv_lparams cvj)(source_majorLevels m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rr_fire rl=source_auxRuleFire m rp` ASSUME_TAC THENL
   [MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;`rhss:kexpr list`]
      SOURCE_TGT_STORED_NESTED_FIRE) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `rl:rec_rule`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `Level_substFn phi(cv_lparams cvj)(FST(cmp:klevel list#kexpr list))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FIRE_CASE3_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`cv:constant_val`;`mI:num`;
      `rp:num`;`rl:rec_rule`;`us:klevel list`;`args:kexpr list`;`margs:kexpr list`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;SOURCE_AUX_RULE_FIRE;FST] THEN
    MATCH_MP_TAC SOURCE_RUNTIME_LEVEL_COMPOSITION THEN ASM_REWRITE_TAC[]]);;
let SOURCE_STORED_PLAIN_FIRE_LEVELS = prove
 (`!phi mode r env d cv mI rP rl cvj us usj args margs cmp.
   rr_fire rl=FirePlain /\ cv_lparams cvj=cv_lparams cv /\ LENGTH us=LENGTH(cv_lparams cv) /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rP rl cvj us usj args margs=INR T ==>
   Level_substFn phi(cv_lparams cvj)usj=Level_substFn phi(cv_lparams cv)us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CASE3_LEVELS)))SOURCE_FIRE_CASE3_LEVELS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Level_substFn phi(cv_lparams cv)(MAP(\p. uc_subst(cv_lparams cv)us(LParam p))(cv_lparams cv))=
    Level_substFn(Level_substFn phi(cv_lparams cv)us)(cv_lparams cv)(MAP LParam(cv_lparams cv))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`phi:kname->num`;`cv_lparams cv`;`us:klevel list`;`cv_lparams cv`;`MAP LParam(cv_lparams cv)`]
      SOURCE_RUNTIME_LEVEL_COMPOSITION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL_MAP;o_DEF;SOURCE_LEVEL_PARAMS;GSYM ALL_MEM];
      REWRITE_TAC[GSYM MAP_o;o_DEF] THEN DISCH_THEN MATCH_ACCEPT_TAC];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_DECLARED_SUBST_RESTRICT]) THEN ASM_REWRITE_TAC[]);;
let source_fire_runtime_levels_theorems=[
 "SOURCE_RUNTIME_LEVEL_COMPOSITION",SOURCE_RUNTIME_LEVEL_COMPOSITION;
 "SOURCE_FIRE_CASE3_LEVELS",SOURCE_FIRE_CASE3_LEVELS;
 "SOURCE_STORED_NESTED_FIRE_LEVELS",SOURCE_STORED_NESTED_FIRE_LEVELS;
 "SOURCE_STORED_PLAIN_FIRE_LEVELS",SOURCE_STORED_PLAIN_FIRE_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRE RUNTIME LEVELS VERIFIED] %s\n%!" name)source_fire_runtime_levels_theorems;;
