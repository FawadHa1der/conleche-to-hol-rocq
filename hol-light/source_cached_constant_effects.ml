(* Operational hit/miss effects, joined to the exact stored-data backing
   lemmas. No semantic fact is part of the operation's branch conditions. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_constant_reads;;
open Source_cached_constant_backing;;
open Source_indexed_env;;
open Source_inference;;
open Source_iota;;
let SOURCE_CACHED_TYPE_AT_STATE = prove
 (`!fe interned n us st value next. source_cachedTypeAt fe interned n us st=INR(value,next) ==>
   next=st \/ next=source_cachedStoreType n us value st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_TYPE_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedTypes st(n,us)`(cases "option")) THENL
   [STRUCT_CASES_TAC(ISPEC `source_indexedFind fe n`(cases "option")) THEN
    REWRITE_TAC[SOURCE_FAIL;distinctness "sum";LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN MESON_TAC[]]);;
let SOURCE_CACHED_VALUE_AT_STATE = prove
 (`!fe interned n us st value next. source_cachedValueAt fe interned n us st=INR(value,next) ==>
   next=st \/ next=source_cachedStoreValue n us value st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_VALUE_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedValues st(n,us)`(cases "option")) THENL
   [DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)
      (ISPEC `source_indexedFind fe n`(cases "option")) THENL
     [ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"];
      STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `ci:constant_info`(cases "constant_info")) THEN
      ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN MESON_TAC[]];
    REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN MESON_TAC[]]);;
let SOURCE_CACHED_RULE_AT_STATE = prove
 (`!fe internedC internedJ c j us st value next.
   source_cachedRuleAt fe internedC internedJ c j us st=INR(value,next) ==>
   next=st \/ next=source_cachedStoreRule c j us value st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_RULE_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedRules st(c,j,us)`(cases "option")) THENL
   [DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)
      (ISPEC `source_indexedFind fe c`(cases "option")) THENL
     [ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"];
      STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `ci:constant_info`(cases "constant_info")) THEN
      ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
      (fun ((asl,w)as goal)->
       let matches th=let _,rhs=dest_eq(concl th) in
        let head,args=strip_comb(rand rhs) in
        if fst(dest_const head)="CIRec" then List.nth args 3 else failwith "recursor" in
       let rules=matches(List.find(fun th->can matches th)(List.map snd asl)) in
       STRUCT_CASES_TAC(ISPEC(mk_comb(mk_comb(`source_findRecRule`,rules),`j:kname`))(cases "option"))goal) THEN
      ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN MESON_TAC[]];
    REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN MESON_TAC[]]);;
let SOURCE_CACHED_TYPE_AT_CORRECT = prove
 (`!mode env fe interned n us st value next. source_cachedOK mode env st /\
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedTypeAt fe interned n us st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?ci. Env_find env n=SOME ci /\
     value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))`,
  MESON_TAC[SOURCE_CACHED_TYPE_AT_READBACK;SOURCE_CACHED_TYPE_AT_STATE;SOURCE_CACHED_STORE_TYPE_OK]);;
let SOURCE_CACHED_VALUE_AT_CORRECT = prove
 (`!mode env fe interned n us st value next. source_cachedOK mode env st /\
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedValueAt fe interned n us st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?cv body hint. Env_find env n=SOME(CIDefn cv body hint) /\
     value=source_instantiateLevels(cv_lparams cv)us body`,
  MESON_TAC[SOURCE_CACHED_VALUE_AT_READBACK;SOURCE_CACHED_VALUE_AT_STATE;SOURCE_CACHED_STORE_VALUE_OK]);;
let SOURCE_CACHED_RULE_AT_CORRECT = prove
 (`!mode env fe internedC internedJ c j us st value next. source_cachedOK mode env st /\
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedRuleAt fe internedC internedJ c j us st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?cv mi rp rules rl. Env_find env c=SOME(CIRec cv mi rp rules) /\
     source_findRecRule rules j=SOME rl /\ value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)`,
  MESON_TAC[SOURCE_CACHED_RULE_AT_READBACK;SOURCE_CACHED_RULE_AT_STATE;SOURCE_CACHED_STORE_RULE_OK]);;
let source_cached_constant_effects_theorems=[
 "SOURCE_CACHED_TYPE_AT_STATE",SOURCE_CACHED_TYPE_AT_STATE;
 "SOURCE_CACHED_VALUE_AT_STATE",SOURCE_CACHED_VALUE_AT_STATE;
 "SOURCE_CACHED_RULE_AT_STATE",SOURCE_CACHED_RULE_AT_STATE;
 "SOURCE_CACHED_TYPE_AT_CORRECT",SOURCE_CACHED_TYPE_AT_CORRECT;
 "SOURCE_CACHED_VALUE_AT_CORRECT",SOURCE_CACHED_VALUE_AT_CORRECT;
 "SOURCE_CACHED_RULE_AT_CORRECT",SOURCE_CACHED_RULE_AT_CORRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CONSTANT EFFECTS VERIFIED] %s\n%!" name)source_cached_constant_effects_theorems;;
