(* Generated eta flags retain their exact source lookup evidence. This
   connects a selected rule to its constructor and parent metadata. *)
open Con_leche;;
open Source_resolution_declaration_growth;;
let SOURCE_REC_ETA_WITNESS = prove
 (`!env c. source_recRuleEtaOf(Env_find env)c ==>
   ?cv np nf tn us tv caps. Env_find env c=SOME(CICtor cv np nf) /\
    getAppFn(source_piResult(cv_type cv))=EConst tn us /\ Env_find env tn=SOME(CIIndAll tv caps) /\
    caps_eta caps /\ caps_etaCtor caps=c /\ cv_lparams cv=cv_lparams tv`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REC_RULE_ETA_OF] THEN
  REPEAT(source_resolution_major_cases_tac THEN ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`a0:constant_val`;`a1:num`;`a2:num`;`a0':kname`;`a1':klevel list`;`a0'':constant_val`;`a1'':ind_caps`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_REC_ETA_GROW = prove
 (`!env out c. source_lookupGrowth env out /\ source_recRuleEtaOf(Env_find env)c ==> source_recRuleEtaOf(Env_find out)c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`c:kname`]SOURCE_REC_ETA_WITNESS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `nf:num`
   (X_CHOOSE_THEN `tn:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `tv:constant_val`
    (X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `Env_find out c=SOME(CICtor cv np nf) /\ Env_find out tn=SOME(CIIndAll tv caps)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH];ASM_REWRITE_TAC[SOURCE_REC_RULE_ETA_OF]]);;
let SOURCE_RULE_ETA_GUARD = new_definition
 `source_ruleEtaGuard env rl <=> rr_eta rl ==> source_recRuleEtaOf(Env_find env)(rr_ctor rl)`;;
let SOURCE_INFO_ETA_GUARD = new_definition
 `source_infoEtaGuard support ci <=> !cv mi rp rules. ci=CIRec cv mi rp rules ==> ALL(source_ruleEtaGuard support)rules`;;
let SOURCE_STORED_ETA_GUARDS = new_definition
 `source_storedEtaGuards support env <=> ALL(source_infoEtaGuard support)(env_consts env)`;;
let SOURCE_RULE_ETA_GROW = prove
 (`!env out rl. source_lookupGrowth env out /\ source_ruleEtaGuard env rl ==> source_ruleEtaGuard out rl`,
  REWRITE_TAC[SOURCE_RULE_ETA_GUARD] THEN MESON_TAC[SOURCE_REC_ETA_GROW]);;
let SOURCE_INFO_ETA_GROW = prove
 (`!env out ci. source_lookupGrowth env out /\ source_infoEtaGuard env ci ==> source_infoEtaGuard out ci`,
  REWRITE_TAC[SOURCE_INFO_ETA_GUARD;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_RULE_ETA_GROW]);;
let SOURCE_STORED_ETA_GROW = prove
 (`!support out env. source_lookupGrowth support out /\ source_storedEtaGuards support env ==> source_storedEtaGuards out env`,
  REWRITE_TAC[SOURCE_STORED_ETA_GUARDS;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_INFO_ETA_GROW]);;
let SOURCE_STORED_ETA_CONS = prove
 (`!support env ci. source_storedEtaGuards support env /\ source_infoEtaGuard support ci ==>
   source_storedEtaGuards support(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_STORED_ETA_GUARDS;env_consts;ALL] THEN MESON_TAC[]);;
let SOURCE_INFO_REC_ETA = prove
 (`!support cv mi rp rules. source_infoEtaGuard support(CIRec cv mi rp rules) <=> ALL(source_ruleEtaGuard support)rules`,
  REWRITE_TAC[SOURCE_INFO_ETA_GUARD;injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_SUM_RULES_ETA_GUARDS = prove
 (`!cs rhss env recName np. ALL(source_ruleEtaGuard env)(source_sumRules(Env_find env)recName np cs rhss)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `rhss:kexpr list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_SUM_RULES;ALL;SOURCE_RULE_ETA_GUARD;rr_eta;rr_ctor]);;
let SOURCE_TGT_RULES_ETA_GUARDS = prove
 (`!env cv rp m rhss. ALL(source_ruleEtaGuard env)(source_tgtStoredRules(Env_find env)cv rp m rhss)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TGT_STORED_RULES;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN REWRITE_TAC[ALL_MAP;o_DEF;SOURCE_RULE_ETA_GUARD;rr_eta;rr_ctor] THEN
  REWRITE_TAC[GSYM SOURCE_RULE_ETA_GUARD;ETA_AX] THEN MATCH_ACCEPT_TAC SOURCE_SUM_RULES_ETA_GUARDS);;
let SOURCE_STORED_ETA_INSTALLED_HEADS = prove
 (`!env. source_storedEtaGuards env env ==> source_resolutionInstalledHeads env env`,
  REWRITE_TAC[SOURCE_STORED_ETA_GUARDS;SOURCE_RESOLUTION_INSTALLED_HEADS;SOURCE_RESOLUTION_HEADS;GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_ruleEtaGuard env)rules` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ENV_FIND_MEMBER;SOURCE_INFO_REC_ETA];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rl:rec_rule`;`cvj:constant_val`;`np:num`;`nf:num`;`tn:kname`;`us:klevel list`;`cvT:constant_val`;`caps:ind_caps`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_recRuleEtaOf(Env_find env)(rr_ctor rl)` MP_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_RULE_ETA_GUARD];
    ASM_REWRITE_TAC[SOURCE_REC_RULE_ETA_OF] THEN ASM_MESON_TAC[distinctness "option"]]);;
let source_resolution_eta_guards_theorems=[
 "SOURCE_REC_ETA_WITNESS",SOURCE_REC_ETA_WITNESS;
 "SOURCE_REC_ETA_GROW",SOURCE_REC_ETA_GROW;
 "SOURCE_RULE_ETA_GROW",SOURCE_RULE_ETA_GROW;
 "SOURCE_INFO_ETA_GROW",SOURCE_INFO_ETA_GROW;
 "SOURCE_STORED_ETA_GROW",SOURCE_STORED_ETA_GROW;
 "SOURCE_STORED_ETA_CONS",SOURCE_STORED_ETA_CONS;
 "SOURCE_INFO_REC_ETA",SOURCE_INFO_REC_ETA;
 "SOURCE_SUM_RULES_ETA_GUARDS",SOURCE_SUM_RULES_ETA_GUARDS;
 "SOURCE_TGT_RULES_ETA_GUARDS",SOURCE_TGT_RULES_ETA_GUARDS;
 "SOURCE_STORED_ETA_INSTALLED_HEADS",SOURCE_STORED_ETA_INSTALLED_HEADS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION ETA GUARDS VERIFIED] %s\n%!" name)source_resolution_eta_guards_theorems;;
