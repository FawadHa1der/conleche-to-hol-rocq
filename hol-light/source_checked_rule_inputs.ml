(* Successful rule validation covers every aligned input recursor and every
   constructor in its actual generated row. *)
open Con_leche;;
open Source_checked_rule_origins;;
let SOURCE_CHECKED_RULE_INPUT = prove
 (`!xs r envT envR g recOf cv c out x.
   source_classRulesOk r envT envR g recOf cv c xs=INR out /\ MEM x xs ==>
   ?rhs. source_classGenRule g recOf(MAP LParam(cv_lparams cv))c x=SOME rhs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `gen:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `rule:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `rs:kexpr list` STRIP_ASSUME_TAC)))))
   (DISJ_CASES_TAC o REWRITE_RULE[MEM])) THENL
   [EXISTS_TAC `gen:kexpr` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`envT:kenv`;`envR:kenv`;`rs:kexpr list`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CHECKED_RECURSOR_INPUTS = prove
 (`!cvs cs r envT envR g recOf out.
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. ?rhss. source_classRulesOk r envT envR g recOf(FST q)(SND q)
    (source_getDefault(source_genCtors g)(SND q)[])=INR rhss)(source_zip cvs cs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ZIP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_ZIP;ALL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `rhss:kexpr list`(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `rest:(constant_val#source_target_major#kexpr list)list` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[SOURCE_ZIP;ALL;FST;SND] THEN CONJ_TAC THENL
   [EXISTS_TAC `rhss:kexpr list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `rest:(constant_val#source_target_major#kexpr list)list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CHECKED_RECURSOR_RULE_INPUT = prove
 (`!r envT envR g recOf cvs cs out k x.
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out /\
   k<LENGTH cvs /\ k<LENGTH cs /\
   MEM x(source_getDefault(source_genCtors g)(EL k cs)[]) ==>
   ?rhs. source_classGenRule g recOf(MAP LParam(cv_lparams(EL k cvs)))(EL k cs)x=SOME rhs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`cs:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`out:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_CHECKED_RECURSOR_INPUTS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `(EL k(cvs:constant_val list),EL k(cs:num list))`) THEN
  REWRITE_TAC[FST;SND] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `source_nthOption(source_zip cvs cs)k=SOME(EL k(cvs:constant_val list),EL k(cs:num list))` MP_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_NTH_ZIP_IFF;SOURCE_NTH_OPTION_RUN];
      REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL]];
    DISCH_THEN(X_CHOOSE_TAC `rhss:kexpr list`) THEN
    MATCH_MP_TAC SOURCE_CHECKED_RULE_INPUT THEN
    MAP_EVERY EXISTS_TAC[`source_getDefault(source_genCtors g)(EL k(cs:num list))[]`;`r:source_calls`;
      `envT:kenv`;`envR:kenv`;`rhss:kexpr list`] THEN ASM_REWRITE_TAC[]]);;
let source_checked_rule_inputs_theorems=[
 "SOURCE_CHECKED_RULE_INPUT",SOURCE_CHECKED_RULE_INPUT;
 "SOURCE_CHECKED_RECURSOR_INPUTS",SOURCE_CHECKED_RECURSOR_INPUTS;
 "SOURCE_CHECKED_RECURSOR_RULE_INPUT",SOURCE_CHECKED_RECURSOR_RULE_INPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED RULE INPUTS VERIFIED] %s\n%!" name)source_checked_rule_inputs_theorems;;
