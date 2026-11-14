(* Accepted block generation supplies the exact constructor ordering for
   each final stored RHS and its ordinary semantic membership contract. *)
open Con_leche;;
open Source_stored_ordinary_rule;;
open Source_accepted_generation_inputs;;
let SOURCE_CHECKED_STORED_ORDINARY_RULE = prove
 (`!r envT envR g recOf cv c rp rhss find rl p tys rd.
   source_generationReady g /\ ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
   source_classesCtors r envT p tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_classRulesOk r envT envR g recOf cv c(source_getDefault(source_genCtors g)c [])=INR rhss /\
   MEM rl(source_tgtStoredRules find cv rp(source_getDefault(source_genClasses g)c source_defaultMajor)rhss) ==>
   ?j x. source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
    rr_ctor rl=cv_name(source_ctorVal x) /\ rr_nfields rl=source_ctorNumFields x /\
    rr_ctorParams rl=source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor) /\
    (ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==> source_ordinaryRuleMembership g c x(rr_rhs rl))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_GENERATED_STORED_ORDINARY_RULE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`envT:kenv`;`envR:kenv`;`recOf:num->kname option`;`cv:constant_val`;
    `rp:num`;`rhss:kexpr list`;`find:kname->constant_info option`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_GENERATED_CTORS_METADATA THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`envT:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_PASS_STORED_ORDINARY_RULES = prove
 (`!r fe rawp isRec q env2 nested block out.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors rawp)) /\
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe rawp isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g. source_generationReady g /\ source_genNumParams g=source_bs_nP(source_passShape q) /\
    source_genParams g=source_passParams q /\ source_genSlots g=source_readSlots(source_passReading q) /\
    (!cv m rhss. MEM(cv,m,rhss)out ==> ?c. MEM c(source_readClasses(source_passReading q)) /\
     m=source_getDefault(source_genClasses g)c source_defaultMajor /\
     (!find rp rl. MEM rl(source_tgtStoredRules find cv rp m rhss) ==> ?j x.
      source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
      rr_ctor rl=cv_name(source_ctorVal x) /\ rr_nfields rl=source_ctorNumFields x /\ rr_ctorParams rl=source_majorNumParams m /\
      (ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==> source_ordinaryRuleMembership g c x(rr_rhs rl))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env2:kenv`;`nested:bool`;`block:constant_info list`;`out:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_PASS_GENERATOR_READY_INPUTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `g:source_class_gen` THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`gens:constant_val list`;`source_readClasses(source_passReading q)`;`r:source_calls`;`env2:kenv`;
    `source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))env2`;`g:source_class_gen`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`;`out:(constant_val#source_target_major#kexpr list)list`;
    `cv:constant_val`;`m:source_target_major`;`rhss:kexpr list`]SOURCE_CHECKED_REC_RULE_ROW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CHECKED_STORED_ORDINARY_RULE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env2:kenv`;
    `source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))env2`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`;`cv:constant_val`;`rp:num`;`rhss:kexpr list`;
    `find:kname->constant_info option`;`source_passShape q`;`MAP cv_type(source_passFormers q)`;`source_passReading q`] THEN ASM_REWRITE_TAC[]);;
let source_pass_stored_rules_theorems=[
 "SOURCE_CHECKED_STORED_ORDINARY_RULE",SOURCE_CHECKED_STORED_ORDINARY_RULE;
 "SOURCE_PASS_STORED_ORDINARY_RULES",SOURCE_PASS_STORED_ORDINARY_RULES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE PASS STORED RULES VERIFIED] %s\n%!" name)source_pass_stored_rules_theorems;;
