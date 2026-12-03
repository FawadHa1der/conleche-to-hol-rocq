(* Actual successful dispatch selects a stored generated rule and exposes
   the same prepared constructor, arity guard, fire checks and result. *)
open Con_leche;;
open Source_iota_facts;;
open Source_nat_growth;;

open Source_rec_names_accepted;;
open Source_resolution_syntax;;
open Source_resolution_reading;;
open Source_declaration_checks;;
open Source_stored_rule_execution;;
open Source_rec_dispatch;;
open Source_rec_value_lookup;;
let SOURCE_RETAINED_LOOKUP_GROWTH = prove
 (`!cval env next out. source_retainedNames cval env next out ==> source_lookupGrowth env out`,
  REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_LOOKUP_GROWTH;SOURCE_RESOLVED] THEN
  MESON_TAC[distinctness "option"]);;
let SOURCE_RETAINED_REC_IOTA_RULE = prove
 (`!r env g rd p nested params tbl ms cvs block rows envR gens recOf i q tys find mode calls d e result us runtimeEnv.
   let out=runtimeEnv in
   let rules=source_tgtStoredRules find(FST q)(source_rulePrefixAt p i)(FST(SND q))(SND(SND q)) in
   source_lookupGrowth(source_consBlockRecsT find p 0 rows env)runtimeEnv /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classesCtors r env p tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows i=SOME q /\
   getAppFn e=EConst(cv_name(FST q))us /\ source_runIota mode calls out d e=INR(SOME result) ==>
   Env_find out(cv_name(FST q))=SOME(CIRec(FST q)(source_majorIdxAt p i)(source_rulePrefixAt p i)rules) /\
   LENGTH us=LENGTH(cv_lparams(FST q)) /\ LENGTH(getAppArgs e)=source_majorIdxAt p i+1 /\
   ?prepared cj usj cvj np nf rl c j x.
    source_prepareMajor mode calls out d(cv_name(FST q))rules(source_nth(source_majorIdxAt p i)(getAppArgs e))=INR prepared /\
    getAppFn prepared=EConst cj usj /\ Env_find out cj=SOME(CICtor cvj np nf) /\
    source_findRecRule rules cj=SOME rl /\
    LENGTH(getAppArgs prepared)=rr_ctorParams rl+rr_nfields rl /\
    source_fireCheck mode calls out d(FST q)(source_majorIdxAt p i)(source_rulePrefixAt p i)rl cvj us usj
      (getAppArgs e)(getAppArgs prepared)=INR T /\
    result=mkAppN(source_instantiateLevels(cv_lparams(FST q))us(rr_rhs rl))
      (APPEND(rule_take(source_rulePrefixAt p i)(getAppArgs e))(rule_drop(rr_ctorParams rl)(getAppArgs prepared))) /\
    source_nthOption(source_readClasses rd)i=SOME c /\ MEM c(source_readClasses rd) /\
    FST(SND q)=source_getDefault(source_genClasses g)c source_defaultMajor /\
    source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
    source_classGenRule g recOf(MAP LParam(cv_lparams(FST q)))c x=SOME(rr_rhs rl) /\
    cj=cv_name(source_ctorVal x) /\ rr_ctor rl=cv_name(source_ctorVal x) /\ rr_nfields rl=source_ctorNumFields x /\
    rr_ctorParams rl=source_majorNumParams(FST(SND q)) /\
    source_callClass rd(source_callRecursor rd c)=c /\ source_callCtor g rd(source_callRecursor rd c)j=x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_NAMES_NODUP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`nested:bool`;`params:kexpr list`;
      `tbl:source_nest_ctor_nf list`;`rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;
      `block:constant_info list`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(source_consBlockRecsT find p 0 rows env)(cv_name(FST(q:constant_val#source_target_major#kexpr list)))=
    SOME(CIRec(FST q)(source_majorIdxAt p i)(source_rulePrefixAt p i)
      (source_tgtStoredRules find(FST q)(source_rulePrefixAt p i)(FST(SND q))(SND(SND q))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
      `p:source_block_shape`;`0`;`env:kenv`;`i:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find runtimeEnv(cv_name(FST(q:constant_val#source_target_major#kexpr list)))=
    SOME(CIRec(FST q)(source_majorIdxAt p i)(source_rulePrefixAt p i)
      (source_tgtStoredRules find(FST q)(source_rulePrefixAt p i)(FST(SND q))(SND(SND q))))` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`cv_name(FST(q:constant_val#source_target_major#kexpr list))`;
     `CIRec(FST(q:constant_val#source_target_major#kexpr list))(source_majorIdxAt p i)(source_rulePrefixAt p i)
       (source_tgtStoredRules find(FST q)(source_rulePrefixAt p i)(FST(SND q))(SND(SND q)))`]
      (REWRITE_RULE[SOURCE_LOOKUP_GROWTH](ASSUME `source_lookupGrowth(source_consBlockRecsT find p 0 rows env)runtimeEnv`))) THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`runtimeEnv:kenv`;`d:num`;
    `e:kexpr`;`result:kexpr`;`cv_name(FST(q:constant_val#source_target_major#kexpr list))`;`us:klevel list`;
    `FST(q:constant_val#source_target_major#kexpr list)`;`source_majorIdxAt p i`;`source_rulePrefixAt p i`;
    `source_tgtStoredRules find(FST(q:constant_val#source_target_major#kexpr list))(source_rulePrefixAt p i)(FST(SND q))(SND(SND q))`]
    SOURCE_STORED_RECURSOR_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o check(fun th->is_eq(concl th) && fst(strip_comb(lhs(concl th)))=`source_iotaPrepared`)) THEN
  REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `cj:kname`(X_CHOOSE_THEN `usj:klevel list`(X_CHOOSE_THEN `cvj:constant_val`
    (X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `rl:rec_rule` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `MEM rl(source_tgtStoredRules find(FST(q:constant_val#source_target_major#kexpr list))
    (source_rulePrefixAt p i)(FST(SND q))(SND(SND q))) /\ rr_ctor rl=cj` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SELECTED_RULE_STORED THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`env:kenv`,`envT:kenv`;`source_rulePrefixAt p i`,`rp:num`])
    (fst(strip_forall(concl SOURCE_STORED_RULE_EXECUTION))))SOURCE_STORED_RULE_EXECUTION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`prepared:kexpr`;`cj:kname`;`usj:klevel list`;`cvj:constant_val`;`np:num`;`nf:num`;
    `rl:rec_rule`;`c:num`;`j:num`;`x:source_class_ctor`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]);;
let source_retained_rec_iota_rule_theorems=["SOURCE_RETAINED_LOOKUP_GROWTH",SOURCE_RETAINED_LOOKUP_GROWTH;
 "SOURCE_RETAINED_REC_IOTA_RULE",SOURCE_RETAINED_REC_IOTA_RULE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED REC IOTA RULE VERIFIED] %s\n%!" name)source_retained_rec_iota_rule_theorems;;
