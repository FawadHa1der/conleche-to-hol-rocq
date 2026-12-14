(* StateC's three lazy stored-data conversions. The index agreement is a
   concrete lookup equation, supplied for pending views by fresh chains.
   The extra interned-name arguments are ignored exactly as upstream. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_level_operation;;
open Source_indexed_env;;
open Source_inference;;
open Source_iota;;
open Source_syntax;;
let SOURCE_CACHED_STORE_TYPE = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager n us value.
  source_cachedStoreType n us value(SourceCachedState ty val rule active simp nz eqv inst eager)=
   SourceCachedState(source_memoInsert(n,us)value ty)val rule active simp nz eqv inst eager`;;
let SOURCE_CACHED_STORE_VALUE = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager n us value.
  source_cachedStoreValue n us value(SourceCachedState ty val rule active simp nz eqv inst eager)=
   SourceCachedState ty(source_memoInsert(n,us)value val)rule active simp nz eqv inst eager`;;
let SOURCE_CACHED_STORE_RULE = new_recursive_definition source_cached_state_RECURSION
 `!ty val rule active simp nz eqv inst eager c j us value.
  source_cachedStoreRule c j us value(SourceCachedState ty val rule active simp nz eqv inst eager)=
   SourceCachedState ty val(source_memoInsert(c,j,us)value rule)active simp nz eqv inst eager`;;
let SOURCE_CACHED_TYPE_AT = new_definition
 `source_cachedTypeAt fe (interned:kname) n us st =
   match source_cachedTypes st(n,us) with
    SOME value -> INR(value,st)
   | NONE -> match source_indexedFind fe n with
      NONE -> source_fail SourceInternal SourceUnresolvedConstant
     | SOME ci -> let cv=toConstantVal ci in
       let value=source_instantiateLevels(cv_lparams cv)us(cv_type cv) in
       INR(value,source_cachedStoreType n us value st)`;;
let SOURCE_CACHED_VALUE_AT = new_definition
 `source_cachedValueAt fe (interned:kname) n us st =
   match source_cachedValues st(n,us) with
    SOME value -> INR(value,st)
   | NONE -> match source_indexedFind fe n with
      SOME(CIDefn cv body hint) ->
       let value=source_instantiateLevels(cv_lparams cv)us body in
       INR(value,source_cachedStoreValue n us value st)
     | _ -> source_fail SourceInternal SourceUnresolvedConstant`;;
let SOURCE_CACHED_RULE_AT = new_definition
 `source_cachedRuleAt fe (internedC:kname) (internedJ:kname) c j us st =
   match source_cachedRules st(c,j,us) with
    SOME value -> INR(value,st)
   | NONE -> match source_indexedFind fe c with
      SOME(CIRec cv mi rp rules) -> (match source_findRecRule rules j with
        NONE -> source_fail SourceInternal SourceUnresolvedConstant
       | SOME rl -> let value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl) in
         INR(value,source_cachedStoreRule c j us value st))
     | _ -> source_fail SourceInternal SourceUnresolvedConstant`;;
let SOURCE_CACHED_TYPE_AT_READBACK = prove
 (`!mode env fe interned n us st value next. source_cachedOK mode env st /\
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedTypeAt fe interned n us st=INR(value,next) ==>
   ?ci. Env_find env n=SOME ci /\
     value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedTypeAt fe interned n us st=INR(value,next)` THEN
  REWRITE_TAC[SOURCE_CACHED_TYPE_AT] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
    (ISPEC `source_cachedTypes st(n,us)`(cases "option")) THENL
   [STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
      (ISPEC `source_indexedFind fe n`(cases "option")) THEN
    REWRITE_TAC[SOURCE_FAIL;distinctness "sum";LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN ASM_MESON_TAC[SOURCE_CACHED_OK]]);;
let SOURCE_CACHED_VALUE_AT_READBACK = prove
 (`!mode env fe interned n us st value next. source_cachedOK mode env st /\
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedValueAt fe interned n us st=INR(value,next) ==>
   ?cv body hint. Env_find env n=SOME(CIDefn cv body hint) /\
     value=source_instantiateLevels(cv_lparams cv)us body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedValueAt fe interned n us st=INR(value,next)` THEN
  REWRITE_TAC[SOURCE_CACHED_VALUE_AT] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
    (ISPEC `source_cachedValues st(n,us)`(cases "option")) THENL
   [DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `ci:constant_info` (fun th -> ASSUME_TAC th THEN SUBST1_TAC th))
      (ISPEC `source_indexedFind fe n`(cases "option")) THENL
     [ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"];
      STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `ci:constant_info`(cases "constant_info")) THEN
      ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN
      ASM_MESON_TAC[]];
    REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN ASM_MESON_TAC[SOURCE_CACHED_OK]]);;
let SOURCE_CACHED_RULE_AT_READBACK = prove
 (`!mode env fe internedC internedJ c j us st value next. source_cachedOK mode env st /\
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedRuleAt fe internedC internedJ c j us st=INR(value,next) ==>
   ?cv mi rp rules rl. Env_find env c=SOME(CIRec cv mi rp rules) /\
     source_findRecRule rules j=SOME rl /\
     value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedRuleAt fe internedC internedJ c j us st=INR(value,next)` THEN
  REWRITE_TAC[SOURCE_CACHED_RULE_AT] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
    (ISPEC `source_cachedRules st(c,j,us)`(cases "option")) THENL
   [DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `ci:constant_info` (fun th -> ASSUME_TAC th THEN SUBST1_TAC th))
      (ISPEC `source_indexedFind fe c`(cases "option")) THENL
     [ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"];
      STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `ci:constant_info`(cases "constant_info")) THEN
      ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
      (fun ((asl,w)as goal)->
       let matches th=let lhs,rhs=dest_eq(concl th) in
        let ci=rand rhs in let head,args=strip_comb ci in
        if fst(dest_const head)="CIRec" then List.nth args 3 else failwith "recursor" in
       let rules=matches(List.find(fun th->can matches th)(List.map snd asl)) in
       STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
         (ISPEC(mk_comb(mk_comb(`source_findRecRule`,rules),`j:kname`))(cases "option"))goal) THEN
      ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN
      ASM_MESON_TAC[]];
    REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN ASM_MESON_TAC[SOURCE_CACHED_OK]]);;
let SOURCE_CACHED_READ_UPDATES_RESIDUE = prove
 (`!st n us value c j.
   (source_cachedResidue(source_cachedStoreType n us value st) <=> source_cachedResidue st) /\
   (source_cachedResidue(source_cachedStoreValue n us value st) <=> source_cachedResidue st) /\
   (source_cachedResidue(source_cachedStoreRule c j us value st) <=> source_cachedResidue st)`,
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_CACHED_STORE_TYPE;SOURCE_CACHED_STORE_VALUE;SOURCE_CACHED_STORE_RULE;
    SOURCE_CACHED_RESIDUE;SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV]);;
let source_cached_constant_reads_theorems=[
 "SOURCE_CACHED_TYPE_AT_READBACK",SOURCE_CACHED_TYPE_AT_READBACK;
 "SOURCE_CACHED_VALUE_AT_READBACK",SOURCE_CACHED_VALUE_AT_READBACK;
 "SOURCE_CACHED_RULE_AT_READBACK",SOURCE_CACHED_RULE_AT_READBACK;
 "SOURCE_CACHED_READ_UPDATES_RESIDUE",SOURCE_CACHED_READ_UPDATES_RESIDUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CONSTANT READS VERIFIED] %s\n%!" name)source_cached_constant_reads_theorems;;
