(* Discharge the concrete indexed lookup equations at a recorded install
   prefix. This endpoint still uses the pure mixed-fuel witness run;
   cached InstallRun's production witness extraction is separate. *)
open Con_leche;;
open Source_cached_constant_effects;;
open Source_cached_invariant;;
open Source_indexed_full_chain;;
open Source_indexed_env;;
open Source_table_records;;
let SOURCE_CACHED_PREFIX_TYPE_READ = prove
 (`!mode pins ds i before pending j after pending' interned n us st value next.
   source_fullTablesWF before /\ source_fullNamesUnique before /\
   source_fueledSplitRun mode pins ds(i,before,pending)(j,after,pending') /\
   source_cachedOK mode(source_flattenEnv before)st /\
   source_cachedTypeAt(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))
     interned n us st=INR(value,next) ==>
   source_cachedOK mode(source_flattenEnv before)next /\
   ?ci. source_fullFind before n=SOME ci /\
     value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))`,
  MESON_TAC[SOURCE_INDEXED_FUELED_SPLIT_PREFIX;SOURCE_FLATTEN_FIND;SOURCE_CACHED_TYPE_AT_CORRECT]);;
let SOURCE_CACHED_PREFIX_VALUE_READ = prove
 (`!mode pins ds i before pending j after pending' interned n us st value next.
   source_fullTablesWF before /\ source_fullNamesUnique before /\
   source_fueledSplitRun mode pins ds(i,before,pending)(j,after,pending') /\
   source_cachedOK mode(source_flattenEnv before)st /\
   source_cachedValueAt(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))
     interned n us st=INR(value,next) ==>
   source_cachedOK mode(source_flattenEnv before)next /\
   ?cv body hint. source_fullFind before n=SOME(CIDefn cv body hint) /\
     value=source_instantiateLevels(cv_lparams cv)us body`,
  MESON_TAC[SOURCE_INDEXED_FUELED_SPLIT_PREFIX;SOURCE_FLATTEN_FIND;SOURCE_CACHED_VALUE_AT_CORRECT]);;
let SOURCE_CACHED_PREFIX_RULE_READ = prove
 (`!mode pins ds i before pending j after pending' internedC internedJ c cj us st value next.
   source_fullTablesWF before /\ source_fullNamesUnique before /\
   source_fueledSplitRun mode pins ds(i,before,pending)(j,after,pending') /\
   source_cachedOK mode(source_flattenEnv before)st /\
   source_cachedRuleAt(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))
     internedC internedJ c cj us st=INR(value,next) ==>
   source_cachedOK mode(source_flattenEnv before)next /\
   ?cv mi rp rules rl. source_fullFind before c=SOME(CIRec cv mi rp rules) /\
     source_findRecRule rules cj=SOME rl /\ value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)`,
  MESON_TAC[SOURCE_INDEXED_FUELED_SPLIT_PREFIX;SOURCE_FLATTEN_FIND;SOURCE_CACHED_RULE_AT_CORRECT]);;
let source_cached_prefix_reads_theorems=[
 "SOURCE_CACHED_PREFIX_TYPE_READ",SOURCE_CACHED_PREFIX_TYPE_READ;
 "SOURCE_CACHED_PREFIX_VALUE_READ",SOURCE_CACHED_PREFIX_VALUE_READ;
 "SOURCE_CACHED_PREFIX_RULE_READ",SOURCE_CACHED_PREFIX_RULE_READ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PREFIX READS VERIFIED] %s\n%!" name)source_cached_prefix_reads_theorems;;
