(* Generated rule records and the source's plain/nested firing metadata. *)
open Con_leche;;
open Source_syntax;;
open Source_iota;;
open Source_block_shape;;
open Source_class_records;;
let SOURCE_REC_RULE_K_OF = new_definition
 `source_recRuleKOf find ctor <=> match find ctor with SOME(CICtor cv np nf) ->
   (match getAppFn(source_piResult(cv_type cv)) with EConst t us ->
     (match find t with SOME(CIIndAll tv caps) -> caps_ruleK caps /\ nf=0 | _ -> F)
    | _ -> F) | _ -> F`;;
let SOURCE_REC_RULE_ETA_OF = new_definition
 `source_recRuleEtaOf find ctor <=> match find ctor with SOME(CICtor cv np nf) ->
   (match getAppFn(source_piResult(cv_type cv)) with EConst t us ->
     (match find t with SOME(CIIndAll tv caps) -> caps_eta caps /\ caps_etaCtor caps=ctor /\ cv_lparams cv=cv_lparams tv | _ -> F)
    | _ -> F) | _ -> F`;;
let SOURCE_SUM_RULES = new_recursive_definition list_RECURSION
 `(!find recName np rhss. source_sumRules find(recName:kname)np [] rhss=[]) /\
  (!c cs find recName np rhss. source_sumRules find(recName:kname)np(CONS c cs)rhss=
   match rhss with [] -> [] | CONS rhs rest ->
    CONS(MK_rec_ruleAll(cv_name(FST c))(SND c)np FirePlain rhs(source_recRuleKOf find(cv_name(FST c)))
     (source_recRuleEtaOf find(cv_name(FST c))))(source_sumRules find recName np cs rest))`;;
let SOURCE_ABSTRACT_PREFIX = new_recursive_definition num_RECURSION
 `(!c e. source_abstractPrefix 0 c e=e) /\
  (!k c e. source_abstractPrefix(SUC k)c e=source_abstractPrefix k(SUC c)(source_abstract1 k c e))`;;
let SOURCE_AUX_RULE_FIRE = new_definition
 `source_auxRuleFire m rp=FireNested(source_majorLevels m)(MAP(source_abstractPrefix rp 0)(source_majorArgs m))`;;
let SOURCE_TGT_STORED_RULES = new_definition
 `source_tgtStoredRules find cv rp m rhss=
   let rules=source_sumRules find(cv_name cv)(source_majorNumParams m)(source_majorCtors m)rhss in
   match source_majorMember m with SOME t -> rules | NONE ->
    MAP(\rl. MK_rec_ruleAll(rr_ctor rl)(rr_nfields rl)(rr_ctorParams rl)(source_auxRuleFire m rp)(rr_rhs rl)(rr_k rl)(rr_eta rl))rules`;;
let SOURCE_CONS_BLOCK_RECS_T = new_recursive_definition list_RECURSION
 `(!find p i env. source_consBlockRecsT find p i [] env=env) /\
  (!q rest find p i env. source_consBlockRecsT find p i(CONS q rest)env=
   source_consBlockRecsT find p(SUC i)rest(MK_env(CONS(CIRec(FST q)(source_majorIdxAt p i)(source_rulePrefixAt p i)
    (source_tgtStoredRules find(FST q)(source_rulePrefixAt p i)(FST(SND q))(SND(SND q))))(env_consts env))(env_tables env)))`;;
let SOURCE_SUM_RULES_RHSS = prove
 (`!cs rhss find recName np. MAP rr_rhs(source_sumRules find recName np cs rhss)=MAP SND(source_zip cs rhss)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_SUM_RULES;SOURCE_ZIP;MAP] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rhss:kexpr list`(cases "list")) THEN ASM_REWRITE_TAC[SOURCE_SUM_RULES;MAP;rr_rhs;SND]);;
let SOURCE_TGT_STORED_RULES_RHSS = prove
 (`!find cv rp m rhss. MAP rr_rhs(source_tgtStoredRules find cv rp m rhss)=MAP SND(source_zip(source_majorCtors m)rhss)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TGT_STORED_RULES;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;rr_rhs;ETA_AX;SOURCE_SUM_RULES_RHSS]);;
let SOURCE_TGT_STORED_NESTED_FIRE = prove
 (`!find cv rp m rhss. source_majorMember m=NONE ==>
   ALL(\rl. rr_fire rl=source_auxRuleFire m rp)(source_tgtStoredRules find cv rp m rhss)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_TGT_STORED_RULES;LET_DEF;LET_END_DEF;ALL_MAP;o_DEF;rr_fire;ALL_T]);;
let SOURCE_CONS_BLOCK_RECS_T_TABLES = prove
 (`!out find p i env. env_tables(source_consBlockRecsT find p i out env)=env_tables env`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;env_tables]);;
let source_rec_store_theorems = [
 "SOURCE_SUM_RULES_RHSS",SOURCE_SUM_RULES_RHSS;
 "SOURCE_TGT_STORED_RULES_RHSS",SOURCE_TGT_STORED_RULES_RHSS;
 "SOURCE_TGT_STORED_NESTED_FIRE",SOURCE_TGT_STORED_NESTED_FIRE;
 "SOURCE_CONS_BLOCK_RECS_T_TABLES",SOURCE_CONS_BLOCK_RECS_T_TABLES];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC STORE VERIFIED] %s\n%!" name)source_rec_store_theorems;;
