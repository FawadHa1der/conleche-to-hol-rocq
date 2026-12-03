(* Actual historical dispatch enters the original fitted graph domain
   using arbitrary current argument values and the retained recursor head. *)
open Con_leche;;
open Source_class_union;;
open Source_generated_call_callee;;

open Graded_kernel;;
open Source_container_retained_exact_fits;;
open Source_runtime_major_value;;
open Source_checked_prefix_grading;;
open Source_fitted_class_union;;
let SOURCE_CONTAINER_RETAINED_GRAPH_INPUT_DOMAIN = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g np incoming gens rows recOf envR nested block find
     j row c phi rho us calls d e result runtimeVal runtimeEnv.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=runtimeVal in
   let out=runtimeEnv in
   let psi=Level_substFn phi(source_recCommonLps shape)us in
   let prefix=MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt shape j)(getAppArgs e)) in
   let indices=MAP(\a. interp S next out(source_readAt d a)phi rho)
     (rule_drop(source_rulePrefixAt shape j)(rule_take(source_majorIdxAt shape j)(getAppArgs e))) in
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   (!psi. source_callsSound S cval env psi(source_core mode)) /\
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find shape 0 rows env)runtimeVal runtimeEnv /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env shape tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots rd /\
   source_classRecTysOk(source_core mode)env g(source_blockK shape)(source_bs_recs shape)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses rd)=INR rows /\
   source_genRecCheck(source_core mode)env shape nested(source_passParams q)(source_passTable q)rd(source_passClasses q)(source_passFormers q)block=INR rows /\
   source_nthOption rows j=SOME row /\ source_nthOption(source_readClasses rd)j=SOME c /\ getAppFn e=EConst(cv_name(FST row))us /\
   source_runIota mode calls out d e=INR(SOME result) /\
   GradedDenoted S next out(source_readAt d e)phi rho /\ ~(interp S next out(source_readAt d e)phi rho=st_pt S) ==>
   source_goodFields S cval env psi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env psi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix /\
   st_mem S(c_unionTagged(st_core S)(source_callRecursor rd c)
     (source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd psi)
      (source_storedClassMember blocks g rd)(source_callRecursor rd c)indices)
     (interp S next out(source_readAt d(source_nth(source_majorIdxAt shape j)(getAppArgs e)))phi rho))
    (source_fittedClassUnion S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
     (source_storedClassLevels blocks g rd psi)(source_storedClassParams S cval env psi(\i. st_empty S)prefix g rd)
     (source_storedClassMember blocks g rd))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CONTAINER_RETAINED_EXACT_FITS)))SOURCE_CONTAINER_RETAINED_EXACT_FITS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr`
    (X_CHOOSE_THEN `slot:num`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(c0:num)=c` SUBST_ALL_TAC THENL [MATCH_ACCEPT_TAC(REWRITE_RULE[injectivity "option"](TRANS
     (SYM(ASSUME `source_nthOption(source_readClasses(source_passReading q))j=SOME(c0:num)`))
     (ASSUME `source_nthOption(source_readClasses(source_passReading q))j=SOME(c:num)`)));ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RECURSOR_PREFIX_GRADED THEN MAP_EVERY EXISTS_TAC
     [`c:num`;`slot:num`;`fvs:kexpr list`;`major:kexpr`;`cv_type(FST(row:constant_val#source_target_major#kexpr list))`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`getAppArgs e`;`\a. interp S(runtimeVal)(runtimeEnv)(source_readAt d a)phi rho`;
    `MAP(\a. interp S(runtimeVal)(runtimeEnv)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)j)(getAppArgs e))`;
    `MAP(\a. interp S(runtimeVal)(runtimeEnv)(source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt(source_passShape q)j)(rule_take(source_majorIdxAt(source_passShape q)j)(getAppArgs e)))`;
    `v:V`;`source_majorIdxAt(source_passShape q)j`]SOURCE_RULE_INPUT_MAJOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SOURCE_FITTED_CLASS_UNION_MEMBER THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CALL_RECURSOR_CLASS];
    REWRITE_TAC[SOURCE_CLASS_CARRIER;SOURCE_CLASS_POINT] THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_container_graph_input_domain_theorems=["SOURCE_CONTAINER_RETAINED_GRAPH_INPUT_DOMAIN",SOURCE_CONTAINER_RETAINED_GRAPH_INPUT_DOMAIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED GRAPH INPUT DOMAIN VERIFIED] %s\n%!" name)source_container_graph_input_domain_theorems;;
