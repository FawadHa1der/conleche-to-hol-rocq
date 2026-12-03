(* Concrete dynamic typeAt/valueAt/ruleAt evaluation. Cache hits perform
   no promise query; misses execute the actual indexed read and update
   exactly the corresponding memo. Full results include checker errors
   and the entire successor cache, with no semantic cache-correctness or
   universal lookup-agreement premise. *)
open Con_leche;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_cached_constant_reads;;
open Source_cached_control;;
open Source_indexed_env;;
open Source_inference;;
open Source_iota;;
open Source_syntax;;
let SOURCE_PROMISE_TYPE_MISS = new_definition
 `source_promiseTypeMiss name us st answer=
   match answer with NONE -> source_fail SourceInternal SourceUnresolvedConstant
   | SOME ci -> let cv=toConstantVal ci in
     let value=source_instantiateLevels(cv_lparams cv)us(cv_type cv) in
     INR(value,source_cachedStoreType name us value st)`;;
let SOURCE_PROMISE_VALUE_MISS = new_definition
 `source_promiseValueMiss name us st answer=
   match answer with SOME(CIDefn cv body hint) ->
     let value=source_instantiateLevels(cv_lparams cv)us body in
     INR(value,source_cachedStoreValue name us value st)
   | _ -> source_fail SourceInternal SourceUnresolvedConstant`;;
let SOURCE_PROMISE_RULE_MISS = new_definition
 `source_promiseRuleMiss c j us st answer=
   match answer with SOME(CIRec cv mi rp rules) ->
    (match source_findRecRule rules j with NONE -> source_fail SourceInternal SourceUnresolvedConstant
     | SOME rl -> let value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl) in
       INR(value,source_cachedStoreRule c j us value st))
   | _ -> source_fail SourceInternal SourceUnresolvedConstant`;;
let SOURCE_PROMISE_TYPE_RUN = new_definition
 `source_promiseTypeRun fe size sync actor name us st before commands result after <=>
   (?value.source_cachedTypes st(name,us)=SOME value /\ commands=[] /\
     result=INR(value,st) /\ after=before) \/
   (source_cachedTypes st(name,us)=NONE /\ ?answer.
    source_promiseIndexFindRun fe size sync actor name before commands answer after /\
    result=source_promiseTypeMiss name us st answer)`;;
let SOURCE_PROMISE_VALUE_RUN = new_definition
 `source_promiseValueRun fe size sync actor name us st before commands result after <=>
   (?value.source_cachedValues st(name,us)=SOME value /\ commands=[] /\
     result=INR(value,st) /\ after=before) \/
   (source_cachedValues st(name,us)=NONE /\ ?answer.
    source_promiseIndexFindRun fe size sync actor name before commands answer after /\
    result=source_promiseValueMiss name us st answer)`;;
let SOURCE_PROMISE_RULE_RUN = new_definition
 `source_promiseRuleRun fe size sync actor c j us st before commands result after <=>
   (?value.source_cachedRules st(c,j,us)=SOME value /\ commands=[] /\
     result=INR(value,st) /\ after=before) \/
   (source_cachedRules st(c,j,us)=NONE /\ ?answer.
    source_promiseIndexFindRun fe size sync actor c before commands answer after /\
    result=source_promiseRuleMiss c j us st answer)`;;
let SOURCE_PROMISE_TYPE_RUN_PROGRESS = prove
 (`!fe size sync actor name us st before commands result after.
   source_promiseTypeRun fe size sync actor name us st before commands result after ==>
   source_forceRun size sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_TYPE_RUN] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_FORCE_RUN]);;
let SOURCE_PROMISE_VALUE_RUN_PROGRESS = prove
 (`!fe size sync actor name us st before commands result after.
   source_promiseValueRun fe size sync actor name us st before commands result after ==>
   source_forceRun size sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_VALUE_RUN] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_FORCE_RUN]);;
let SOURCE_PROMISE_RULE_RUN_PROGRESS = prove
 (`!fe size sync actor c j us st before commands result after.
   source_promiseRuleRun fe size sync actor c j us st before commands result after ==>
   source_forceRun size sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_RULE_RUN] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_FORCE_RUN]);;
let SOURCE_PROMISE_TYPE_FINAL = prove
 (`!fe size sync actor interned name us st before commands result after rest final.
   source_forceGood before /\ source_promiseTypeRun fe size sync actor name us st before commands result after /\
   source_forceRun size sync rest after final ==>
   source_cachedTypeAt(source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises final)))
    interned name us st=result`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_TYPE_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_TYPE_AT] THEN
  SUBGOAL_THEN `source_indexedFind(source_promiseIndex fe
     (source_promiseSnapshot size(source_forcePromises final)))name=answer` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROMISE_INDEX_FIND_FINAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_TYPE_MISS]);;
let SOURCE_PROMISE_VALUE_FINAL = prove
 (`!fe size sync actor interned name us st before commands result after rest final.
   source_forceGood before /\ source_promiseValueRun fe size sync actor name us st before commands result after /\
   source_forceRun size sync rest after final ==>
   source_cachedValueAt(source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises final)))
    interned name us st=result`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_VALUE_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_VALUE_AT] THEN
  SUBGOAL_THEN `source_indexedFind(source_promiseIndex fe
     (source_promiseSnapshot size(source_forcePromises final)))name=answer` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROMISE_INDEX_FIND_FINAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_VALUE_MISS]);;
let SOURCE_PROMISE_RULE_FINAL = prove
 (`!fe size sync actor internedC internedJ c j us st before commands result after rest final.
   source_forceGood before /\ source_promiseRuleRun fe size sync actor c j us st before commands result after /\
   source_forceRun size sync rest after final ==>
   source_cachedRuleAt(source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises final)))
    internedC internedJ c j us st=result`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_RULE_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_RULE_AT] THEN
  SUBGOAL_THEN `source_indexedFind(source_promiseIndex fe
     (source_promiseSnapshot size(source_forcePromises final)))c=answer` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROMISE_INDEX_FIND_FINAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_RULE_MISS]);;
let source_actual_promise_cached_reads_theorems=[
 "SOURCE_PROMISE_TYPE_RUN_PROGRESS",SOURCE_PROMISE_TYPE_RUN_PROGRESS;
 "SOURCE_PROMISE_VALUE_RUN_PROGRESS",SOURCE_PROMISE_VALUE_RUN_PROGRESS;
 "SOURCE_PROMISE_RULE_RUN_PROGRESS",SOURCE_PROMISE_RULE_RUN_PROGRESS;
 "SOURCE_PROMISE_TYPE_FINAL",SOURCE_PROMISE_TYPE_FINAL;
 "SOURCE_PROMISE_VALUE_FINAL",SOURCE_PROMISE_VALUE_FINAL;
 "SOURCE_PROMISE_RULE_FINAL",SOURCE_PROMISE_RULE_FINAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE CACHED READS VERIFIED] %s\n%!" name)source_actual_promise_cached_reads_theorems;;
