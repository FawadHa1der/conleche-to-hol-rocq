(* Final stored rules preserve constructor order, raw RHS bytes and the
   source's plain/nested firing and K/eta metadata exactly. *)
open Con_leche;;
open Source_rec_store;;
open Source_minor_selection;;
let SOURCE_SUM_RULES_MAP = prove
 (`!cs rhss find recName np. source_sumRules find recName np cs rhss=
   MAP(\q. MK_rec_ruleAll(cv_name(FST(FST q)))(SND(FST q))np FirePlain(SND q)
      (source_recRuleKOf find(cv_name(FST(FST q))))(source_recRuleEtaOf find(cv_name(FST(FST q)))))
    (source_zip cs rhss)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `rhss:kexpr list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_SUM_RULES;SOURCE_ZIP;MAP;FST;SND]);;
let SOURCE_SUM_RULES_AT = prove
 (`!cs rhss find recName np j ca rhs. source_nthOption cs j=SOME ca /\ source_nthOption rhss j=SOME rhs ==>
   source_nthOption(source_sumRules find recName np cs rhss)j=
    SOME(MK_rec_ruleAll(cv_name(FST ca))(SND ca)np FirePlain rhs
      (source_recRuleKOf find(cv_name(FST ca)))(source_recRuleEtaOf find(cv_name(FST ca))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_zip cs rhss)j=SOME(ca:constant_val#num,rhs:kexpr)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_ZIP_IFF];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_SUM_RULES_MAP;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_STORED_RULES_AT = prove
 (`!find cv rp m rhss j ca rhs.
   source_nthOption(source_majorCtors m)j=SOME ca /\ source_nthOption rhss j=SOME rhs ==>
   source_nthOption(source_tgtStoredRules find cv rp m rhss)j=
    SOME(MK_rec_ruleAll(cv_name(FST ca))(SND ca)(source_majorNumParams m)
      (match source_majorMember m with SOME t -> FirePlain | NONE -> source_auxRuleFire m rp)rhs
      (source_recRuleKOf find(cv_name(FST ca)))(source_recRuleEtaOf find(cv_name(FST ca))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_majorCtors m`;`rhss:kexpr list`;`find:kname->constant_info option`;`cv_name cv`;
    `source_majorNumParams m`;`j:num`;`ca:constant_val#num`;`rhs:kexpr`]SOURCE_SUM_RULES_AT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_TGT_STORED_RULES;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;rr_ctor;rr_nfields;rr_ctorParams;rr_rhs;rr_k;rr_eta]);;
let SOURCE_STORED_RULES_MEMBER = prove
 (`!find cv rp m rhss rl. MEM rl(source_tgtStoredRules find cv rp m rhss) ==>
   ?j ca rhs. source_nthOption(source_majorCtors m)j=SOME ca /\ source_nthOption rhss j=SOME rhs /\
    rl=MK_rec_ruleAll(cv_name(FST ca))(SND ca)(source_majorNumParams m)
      (match source_majorMember m with SOME t -> FirePlain | NONE -> source_auxRuleFire m rp)rhs
      (source_recRuleKOf find(cv_name(FST ca)))(source_recRuleEtaOf find(cv_name(FST ca)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TGT_STORED_RULES;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  (REWRITE_TAC[SOURCE_SUM_RULES_MAP;GSYM MAP_o;o_DEF;rr_ctor;rr_nfields;rr_ctorParams;rr_rhs;rr_k;rr_eta;MEM_MAP;EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv0:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?j. source_nthOption(source_zip(source_majorCtors m)rhss)j=SOME((cv0:constant_val,nf:num),rhs:kexpr)` MP_TAC THENL
   [UNDISCH_TAC `MEM((cv0:constant_val,nf:num),rhs:kexpr)(source_zip(source_majorCtors m)rhss)` THEN
    REWRITE_TAC[MEM_EXISTS_EL;SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_NTH_ZIP_IFF] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC[`j:num`;`cv0:constant_val`;`nf:num`;`rhs:kexpr`] THEN ASM_REWRITE_TAC[FST;SND]]));;
let source_stored_rule_origins_theorems=[
 "SOURCE_SUM_RULES_MAP",SOURCE_SUM_RULES_MAP;
 "SOURCE_SUM_RULES_AT",SOURCE_SUM_RULES_AT;
 "SOURCE_STORED_RULES_AT",SOURCE_STORED_RULES_AT;
 "SOURCE_STORED_RULES_MEMBER",SOURCE_STORED_RULES_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE STORED RULE ORIGINS VERIFIED] %s\n%!" name)source_stored_rule_origins_theorems;;
