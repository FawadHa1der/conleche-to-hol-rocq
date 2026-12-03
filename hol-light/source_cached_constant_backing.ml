(* Lazy stored-data writes preserve the full cache invariant. The new
   entries are justified by actual stored lookup and literal substitution;
   all other memo fields are retained. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_level_operation;;
open Source_cached_constant_reads;;
let SOURCE_CACHED_TYPES_BACKED = new_definition
 `source_cachedTypesBacked env memo <=> !n us value. memo(n,us)=SOME value ==>
   ?ci. Env_find env n=SOME ci /\
    value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))`;;
let SOURCE_CACHED_VALUES_BACKED = new_definition
 `source_cachedValuesBacked env memo <=> !n us value. memo(n,us)=SOME value ==>
   ?cv body hint. Env_find env n=SOME(CIDefn cv body hint) /\
    value=source_instantiateLevels(cv_lparams cv)us body`;;
let SOURCE_CACHED_RULES_BACKED = new_definition
 `source_cachedRulesBacked env memo <=> !c j us value. memo(c,j,us)=SOME value ==>
   ?cv mi rp rules rl. Env_find env c=SOME(CIRec cv mi rp rules) /\
    source_findRecRule rules j=SOME rl /\ value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)`;;
let SOURCE_CACHED_TYPES_INSERT_BACKED = prove
 (`!env memo n us value. source_cachedTypesBacked env memo /\
   (?ci. Env_find env n=SOME ci /\
    value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) ==>
   source_cachedTypesBacked env(source_memoInsert(n,us)value memo)`,
  REWRITE_TAC[SOURCE_CACHED_TYPES_BACKED;SOURCE_MEMO_INSERT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[PAIR_EQ]);;
let SOURCE_CACHED_VALUES_INSERT_BACKED = prove
 (`!env memo n us value. source_cachedValuesBacked env memo /\
   (?cv body hint. Env_find env n=SOME(CIDefn cv body hint) /\
    value=source_instantiateLevels(cv_lparams cv)us body) ==>
   source_cachedValuesBacked env(source_memoInsert(n,us)value memo)`,
  REWRITE_TAC[SOURCE_CACHED_VALUES_BACKED;SOURCE_MEMO_INSERT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[PAIR_EQ]);;
let SOURCE_CACHED_RULES_INSERT_BACKED = prove
 (`!env memo c j us value. source_cachedRulesBacked env memo /\
   (?cv mi rp rules rl. Env_find env c=SOME(CIRec cv mi rp rules) /\
    source_findRecRule rules j=SOME rl /\ value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)) ==>
   source_cachedRulesBacked env(source_memoInsert(c,j,us)value memo)`,
  REWRITE_TAC[SOURCE_CACHED_RULES_BACKED;SOURCE_MEMO_INSERT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[PAIR_EQ]);;
let SOURCE_CACHED_OK_RECORD = prove
 (`!mode env ty val rule active simp nz eqv inst eager.
   source_cachedOK mode env(SourceCachedState ty val rule active simp nz eqv inst eager) <=>
   source_cachedTypesBacked env ty /\ source_cachedValuesBacked env val /\
   source_cachedRulesBacked env rule /\ source_cachedModeOK mode env active /\
   (!u v. simp u=SOME v ==> v=uc_simplify u) /\
   (!u b. nz u=SOME b ==> b=uc_nonzero u) /\
   (!l r b. eqv(l,r)=SOME b ==> uc_equiv l r=SOME b) /\
   (!k vs d value. inst(k,vs,d)=SOME value ==> value=source_instantiateList vs k d) /\
   source_cachedModeOK(source_toEager mode)env eager`,
  REWRITE_TAC[SOURCE_CACHED_OK;SOURCE_CACHED_RESIDUE;SOURCE_CACHED_TYPES_BACKED;
    SOURCE_CACHED_VALUES_BACKED;SOURCE_CACHED_RULES_BACKED;SOURCE_CACHED_TYPES;
    SOURCE_CACHED_VALUES;SOURCE_CACHED_RULES;SOURCE_CACHED_ACTIVE;SOURCE_CACHED_EAGER;
    SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV;SOURCE_CACHED_INST] THEN
  MESON_TAC[]);;
let SOURCE_CACHED_STORE_TYPE_OK = prove
 (`!st mode env n us value. source_cachedOK mode env st /\
   (?ci. Env_find env n=SOME ci /\
    value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) ==>
   source_cachedOK mode env(source_cachedStoreType n us value st)`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_STORE_TYPE;SOURCE_CACHED_OK_RECORD] THEN
  MESON_TAC[SOURCE_CACHED_TYPES_INSERT_BACKED]);;
let SOURCE_CACHED_STORE_VALUE_OK = prove
 (`!st mode env n us value. source_cachedOK mode env st /\
   (?cv body hint. Env_find env n=SOME(CIDefn cv body hint) /\
    value=source_instantiateLevels(cv_lparams cv)us body) ==>
   source_cachedOK mode env(source_cachedStoreValue n us value st)`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_STORE_VALUE;SOURCE_CACHED_OK_RECORD] THEN
  MESON_TAC[SOURCE_CACHED_VALUES_INSERT_BACKED]);;
let SOURCE_CACHED_STORE_RULE_OK = prove
 (`!st mode env c j us value. source_cachedOK mode env st /\
   (?cv mi rp rules rl. Env_find env c=SOME(CIRec cv mi rp rules) /\
    source_findRecRule rules j=SOME rl /\ value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)) ==>
   source_cachedOK mode env(source_cachedStoreRule c j us value st)`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_STORE_RULE;SOURCE_CACHED_OK_RECORD] THEN
  MESON_TAC[SOURCE_CACHED_RULES_INSERT_BACKED]);;
let source_cached_constant_backing_theorems=[
 "SOURCE_CACHED_TYPES_INSERT_BACKED",SOURCE_CACHED_TYPES_INSERT_BACKED;
 "SOURCE_CACHED_VALUES_INSERT_BACKED",SOURCE_CACHED_VALUES_INSERT_BACKED;
 "SOURCE_CACHED_RULES_INSERT_BACKED",SOURCE_CACHED_RULES_INSERT_BACKED;
 "SOURCE_CACHED_OK_RECORD",SOURCE_CACHED_OK_RECORD;
 "SOURCE_CACHED_STORE_TYPE_OK",SOURCE_CACHED_STORE_TYPE_OK;
 "SOURCE_CACHED_STORE_VALUE_OK",SOURCE_CACHED_STORE_VALUE_OK;
 "SOURCE_CACHED_STORE_RULE_OK",SOURCE_CACHED_STORE_RULE_OK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CONSTANT BACKING VERIFIED] %s\n%!" name)source_cached_constant_backing_theorems;;
