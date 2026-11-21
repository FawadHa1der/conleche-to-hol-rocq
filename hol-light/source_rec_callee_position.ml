(* A generated recursive call selects the same declaration and class
   position in the final checked recursor store. *)
open Con_leche;;
open Source_rec_indices;;
open Source_generated_callee_selection;;
let SOURCE_RECS_RULES_DECLARATIONS = prove
 (`!cvs cs r envT envR g recOf rows. source_classRecsRulesOk r envT envR g recOf cvs cs=INR rows ==>
   MAP FST rows=MAP FST(source_zip cvs cs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_ZIP;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MAP];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_ZIP;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[MAP;FST] THEN ASM_MESON_TAC[]]);;
let SOURCE_RECS_RULES_FULL_DECLARATIONS = prove
 (`!cvs cs r envT envR g recOf rows. LENGTH(cvs:constant_val list)=LENGTH(cs:num list) /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR rows ==> MAP FST rows=cvs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`cs:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`]SOURCE_RECS_RULES_DECLARATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_ZIP_LEFT THEN ASM_REWRITE_TAC[]);;
let SOURCE_CLASS_REC_OF_ROW = prove
 (`!gens classes r envT envR g recOf rows c name.
   LENGTH(gens:constant_val list)=LENGTH(classes:num list) /\
   source_classRecsRulesOk r envT envR g recOf gens classes=INR rows /\
   source_classRecOf classes gens c=SOME name ==>
   ?j q. source_nthOption rows j=SOME q /\ source_nthOption gens j=SOME(FST q) /\
    source_nthOption classes j=SOME c /\ name=cv_name(FST q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP FST(rows:(constant_val#source_target_major#kexpr list)list)=gens` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECS_RULES_FULL_DECLARATIONS THEN
    MAP_EVERY EXISTS_TAC[`classes:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
      `g:source_class_gen`;`recOf:num->kname option`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_classRecOf classes gens c=SOME name` THEN
  REWRITE_TAC[SOURCE_CLASS_REC_OF;SOURCE_OPTION_MAP_SOME] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL[`list_of_seq I(LENGTH(gens:constant_val list))`;
    `\j. source_getDefault(classes:num list)j 0=c`;`j:num`]SOURCE_FIND_SOME) THEN
  ASM_REWRITE_TAC[SOURCE_SEQ_MEMBER;I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(rows:(constant_val#source_target_major#kexpr list)list)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:(constant_val list)->num`(ASSUME `MAP FST(rows:(constant_val#source_target_major#kexpr list)list)=gens`)) THEN
    REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`EL j(rows:(constant_val#source_target_major#kexpr list)list)`] THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_GET_DEFAULT] THEN
  SUBGOAL_THEN `EL j(gens:constant_val list)=FST(EL j(rows:(constant_val#source_target_major#kexpr list)list))` ASSUME_TAC THENL
   [UNDISCH_TAC `MAP FST(rows:(constant_val#source_target_major#kexpr list)list)=gens` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[EL_MAP];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `j:num=i`]) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_getDefault(classes:num list)i 0=c` THEN ASM_SIMP_TAC[SOURCE_GET_DEFAULT]);;
let source_rec_callee_position_theorems=[
 "SOURCE_RECS_RULES_DECLARATIONS",SOURCE_RECS_RULES_DECLARATIONS;
 "SOURCE_RECS_RULES_FULL_DECLARATIONS",SOURCE_RECS_RULES_FULL_DECLARATIONS;
 "SOURCE_CLASS_REC_OF_ROW",SOURCE_CLASS_REC_OF_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC CALLEE POSITION VERIFIED] %s\n%!" name)source_rec_callee_position_theorems;;
