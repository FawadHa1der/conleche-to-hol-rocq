(* Rule generation succeeds for the actual selected constructor position,
   independently of whether the candidate constructor lies in the true carrier. *)
open Con_leche;;
open Source_generated_caller_selection;;
open Source_generated_callee_selection;;
open Source_generated_class_bounds;;
open Source_checked_rule_inputs;;
open Source_generated_call_data;;
open Source_nest_context;;
let SOURCE_FITTED_CANDIDATE_RULE_RUN = prove
 (`!r fe p isRec q env tys g rd k j ca recK stream gens envR rules.
   source_checkBlockPass r fe p isRec=INR q /\ rd=source_passReading q /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors r env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   k<LENGTH(source_readClasses rd) /\
   source_nthOption(source_majorCtors(source_getDefault(source_genClasses g)(source_callClass rd k)source_defaultMajor))j=SOME ca /\
   source_classRecTysOk r env g recK(source_bs_recs(source_passShape q))stream(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses rd)gens)
    gens(source_readClasses rd)=INR rules ==>
   ?rhs. source_classGenRule g(source_classRecOf(source_readClasses rd)gens)
    (MAP LParam(cv_lparams(EL k gens)))(source_callClass rd k)(source_callCtor g rd k j)=SOME rhs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun goal->Printf.printf "[CANDIDATE RULE stage call-bound]\n%!";ALL_TAC goal) THEN
  SUBGOAL_THEN `source_callClass rd k<LENGTH(source_genClasses g)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading q`)]
     (SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  (fun goal->Printf.printf "[CANDIDATE RULE stage ctor-member]\n%!";ALL_TAC goal) THEN
  SUBGOAL_THEN `MEM(source_callCtor g rd k j)(source_getDefault(source_genCtors g)(source_callClass rd k)[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`ca:constant_val#num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  (fun goal->Printf.printf "[CANDIDATE RULE stage rec-count]\n%!";ALL_TAC goal) THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses rd)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `rd=source_passReading q`] THEN MATCH_MP_TAC SOURCE_PASS_GENERATED_RECURSOR_COUNT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
     `env:kenv`;`g:source_class_gen`;`recK:num`;`stream:constant_val list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  (fun goal->Printf.printf "[CANDIDATE RULE stage class-el]\n%!";ALL_TAC goal) THEN
  SUBGOAL_THEN `source_callClass rd k=EL k(source_readClasses rd)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_CALL_CLASS;SOURCE_GET_DEFAULT];ALL_TAC] THEN
  (fun goal->Printf.printf "[CANDIDATE RULE stage final]\n%!";ALL_TAC goal) THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `source_callClass rd k=EL k(source_readClasses rd)`)]
   (SPECL[`r:source_calls`;`env:kenv`;`envR:kenv`;`g:source_class_gen`;
    `source_classRecOf(source_readClasses rd)gens`;`gens:constant_val list`;`source_readClasses rd`;
    `rules:(constant_val#source_target_major#kexpr list)list`;`k:num`;`source_callCtor g rd k j`]
    SOURCE_CHECKED_RECURSOR_RULE_INPUT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN ACCEPT_TAC]);;
let source_fitted_candidate_rule_run_theorems=[
 "SOURCE_FITTED_CANDIDATE_RULE_RUN",SOURCE_FITTED_CANDIDATE_RULE_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CANDIDATE RULE RUN VERIFIED] %s\n%!" name)source_fitted_candidate_rule_run_theorems;;
