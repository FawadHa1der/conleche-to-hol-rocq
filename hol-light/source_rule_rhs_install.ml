(* The actual rule checker supplies the syntactic RHS invariant used by the
   structural knot. Generated records preserve the checked RHS verbatim. *)
open Con_leche;;
open Source_rec_rulecheck;;
open Source_rec_stage;;
open Source_rec_store;;
open Source_rule_scope;;
let SOURCE_CLASS_RULE_RHS_SCOPE = prove
 (`!r envT envR cv n gen out. source_classRuleOk r envT envR cv n gen=INR out ==>
   source_fvarRange out=0 /\ source_bvarBound out=0`,
  REWRITE_TAC[SOURCE_CLASS_RULE_RUN;SOURCE_HAS_FVAR] THEN MESON_TAC[]);;
let SOURCE_CLASS_RULES_RHS_SCOPE = prove
 (`!xs r envT envR g recOf cv c out. source_classRulesOk r envT envR g recOf cv c xs=INR out ==>
   ALL(\rhs. source_fvarRange rhs=0 /\ source_bvarBound rhs=0)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[SOURCE_CLASS_RULE_RHS_SCOPE]);;
let SOURCE_CLASS_RECS_RHS_SCOPE = prove
 (`!cvs cs r envT envR g recOf out. source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. ALL(\rhs. source_fvarRange rhs=0 /\ source_bvarBound rhs=0)(SND(SND q)))out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[ALL;SND] THEN ASM_MESON_TAC[SOURCE_CLASS_RULES_RHS_SCOPE]]);;
let SOURCE_GEN_REC_RHS_SCOPE = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ALL(\q. ALL(\rhs. source_fvarRange rhs=0 /\ source_bvarBound rhs=0)(SND(SND q)))out`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CLASS_RECS_RHS_SCOPE]);;
let SOURCE_SUM_RULE_RHS_SCOPE = prove
 (`!cs rhss find recName np. ALL(\rhs. source_fvarRange rhs=0 /\ source_bvarBound rhs=0)rhss ==>
   ALL(\rl. source_fvarRange(rr_rhs rl)=0 /\ source_bvarBound(rr_rhs rl)=0)(source_sumRules find recName np cs rhss)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SUM_RULES;ALL] THEN
  STRUCT_CASES_TAC(ISPEC `rhss:kexpr list`(cases "list")) THEN
  ASM_SIMP_TAC[ALL;rr_rhs]);;
let SOURCE_TGT_RULE_RHS_SCOPE = prove
 (`!find cv rp m rhss. ALL(\rhs. source_fvarRange rhs=0 /\ source_bvarBound rhs=0)rhss ==>
   ALL(\rl. source_fvarRange(rr_rhs rl)=0 /\ source_bvarBound(rr_rhs rl)=0)(source_tgtStoredRules find cv rp m rhss)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TGT_STORED_RULES;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  REWRITE_TAC[ALL_MAP;o_DEF;rr_rhs] THEN ASM_MESON_TAC[SOURCE_SUM_RULE_RHS_SCOPE]);;
let SOURCE_RULE_RHS_EMPTY = prove
 (`source_ruleRhsScoped Env_empty`,
  REWRITE_TAC[SOURCE_RULE_RHS_SCOPED;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_RULE_RHS_CONS = prove
 (`!env ci. source_ruleRhsScoped env /\
   (!cv mI rP rules. ci=CIRec cv mI rP rules ==> ALL(\rl. source_fvarRange(rr_rhs rl)=0 /\ source_bvarBound(rr_rhs rl)=0)rules) ==>
   source_ruleRhsScoped(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_RULE_RHS_SCOPED] THEN MESON_TAC[SOURCE_LOOKUP_FRESH_ENTRY]);;
let SOURCE_CONS_BLOCK_RECS_RHS_SCOPE = prove
 (`!out find p i env. source_ruleRhsScoped env /\
   ALL(\q. ALL(\rhs. source_fvarRange rhs=0 /\ source_bvarBound rhs=0)(SND(SND q)))out ==>
   source_ruleRhsScoped(source_consBlockRecsT find p i out env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RULE_RHS_CONS THEN ASM_REWRITE_TAC[injectivity "constant_info"] THEN
  ASM_MESON_TAC[SOURCE_TGT_RULE_RHS_SCOPE]);;
let SOURCE_GEN_REC_INSTALLED_RHS_SCOPE = prove
 (`!r env p nested params tbl rd ms cvs block out find i base.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out /\ source_ruleRhsScoped base ==>
   source_ruleRhsScoped(source_consBlockRecsT find p i out base)`,
  MESON_TAC[SOURCE_GEN_REC_RHS_SCOPE;SOURCE_CONS_BLOCK_RECS_RHS_SCOPE]);;
let source_rule_rhs_install_theorems=[
 "SOURCE_CLASS_RULE_RHS_SCOPE",SOURCE_CLASS_RULE_RHS_SCOPE;
 "SOURCE_CLASS_RULES_RHS_SCOPE",SOURCE_CLASS_RULES_RHS_SCOPE;
 "SOURCE_CLASS_RECS_RHS_SCOPE",SOURCE_CLASS_RECS_RHS_SCOPE;
 "SOURCE_GEN_REC_RHS_SCOPE",SOURCE_GEN_REC_RHS_SCOPE;
 "SOURCE_SUM_RULE_RHS_SCOPE",SOURCE_SUM_RULE_RHS_SCOPE;
 "SOURCE_TGT_RULE_RHS_SCOPE",SOURCE_TGT_RULE_RHS_SCOPE;
 "SOURCE_RULE_RHS_EMPTY",SOURCE_RULE_RHS_EMPTY;
 "SOURCE_RULE_RHS_CONS",SOURCE_RULE_RHS_CONS;
 "SOURCE_CONS_BLOCK_RECS_RHS_SCOPE",SOURCE_CONS_BLOCK_RECS_RHS_SCOPE;
 "SOURCE_GEN_REC_INSTALLED_RHS_SCOPE",SOURCE_GEN_REC_INSTALLED_RHS_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RULE RHS INSTALL VERIFIED] %s\n%!" name)source_rule_rhs_install_theorems;;
