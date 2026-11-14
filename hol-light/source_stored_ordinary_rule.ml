(* The actual final rule metadata identifies the same generated constructor
   and RHS that passed the source rule loop. No alternate rule body is used. *)
open Con_leche;;
open Source_stored_rule_origins;;
open Source_class_ctor_order;;
open Source_pass_ordinary_values;;
let SOURCE_GENERATED_STORED_RULE_ORIGIN = prove
 (`!r envT envR g recOf cv c m rp rhss find rl.
   MAP(\x. (source_ctorVal x,source_ctorNumFields x))(source_getDefault(source_genCtors g)c [])=source_majorCtors m /\
   source_classRulesOk r envT envR g recOf cv c(source_getDefault(source_genCtors g)c [])=INR rhss /\
   MEM rl(source_tgtStoredRules find cv rp m rhss) ==>
   ?j x. source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
    source_nthOption rhss j=SOME(rr_rhs rl) /\
    source_classGenRule g recOf(MAP LParam(cv_lparams cv))c x=SOME(rr_rhs rl) /\
    rr_ctor rl=cv_name(source_ctorVal x) /\ rr_nfields rl=source_ctorNumFields x /\
    rr_ctorParams rl=source_majorNumParams m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;`rhss:kexpr list`;`rl:rec_rule`]
    SOURCE_STORED_RULES_MEMBER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `ca:constant_val#num`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?x. source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
    (source_ctorVal x,source_ctorNumFields x)=ca` STRIP_ASSUME_TAC THENL
   [MP_TAC(AP_TERM `\xs:(constant_val#num)list. source_nthOption xs j`(ASSUME
     `MAP(\x. (source_ctorVal x,source_ctorNumFields x))(source_getDefault(source_genCtors g)c [])=source_majorCtors m`)) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ca=(source_ctorVal x,source_ctorNumFields x)` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`x:source_class_ctor`] THEN ASM_REWRITE_TAC[rr_rhs;rr_ctor;rr_nfields;rr_ctorParams;FST;SND] THEN
  MP_TAC(SPECL[`source_getDefault(source_genCtors g)c []`;`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;
    `recOf:num->kname option`;`cv:constant_val`;`c:num`;`rhss:kexpr list`;`j:num`;`x:source_class_ctor`;`rhs:kexpr`]
    SOURCE_CHECKED_RULES_AT) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_GENERATED_STORED_ORDINARY_RULE = prove
 (`!r envT envR g recOf cv c m rp rhss find rl.
   source_generationReady g /\ ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
   MAP(\x. (source_ctorVal x,source_ctorNumFields x))(source_getDefault(source_genCtors g)c [])=source_majorCtors m /\
   source_classRulesOk r envT envR g recOf cv c(source_getDefault(source_genCtors g)c [])=INR rhss /\
   MEM rl(source_tgtStoredRules find cv rp m rhss) ==>
   ?j x. source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
    rr_ctor rl=cv_name(source_ctorVal x) /\ rr_nfields rl=source_ctorNumFields x /\ rr_ctorParams rl=source_majorNumParams m /\
    (ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==> source_ordinaryRuleMembership g c x(rr_rhs rl))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;`recOf:num->kname option`;
    `cv:constant_val`;`c:num`;`m:source_target_major`;`rp:num`;`rhss:kexpr list`;`find:kname->constant_info option`;`rl:rec_rule`]
    SOURCE_GENERATED_STORED_RULE_ORIGIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`x:source_class_ctor`] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CHECKED_ORDINARY_RULE_CONTRACT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`envT:kenv`;`envR:kenv`;`recOf:num->kname option`;`cv:constant_val`;`rhss:kexpr list`;`j:num`] THEN
  ASM_REWRITE_TAC[]);;
let source_stored_ordinary_rule_theorems=[
 "SOURCE_GENERATED_STORED_RULE_ORIGIN",SOURCE_GENERATED_STORED_RULE_ORIGIN;
 "SOURCE_GENERATED_STORED_ORDINARY_RULE",SOURCE_GENERATED_STORED_ORDINARY_RULE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE STORED ORDINARY RULE VERIFIED] %s\n%!" name)source_stored_ordinary_rule_theorems;;
