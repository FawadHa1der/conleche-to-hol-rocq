(* A telescope opened with the generator's actual fresh variables has
   exactly the extracted domains and the actual specialized result. *)
open Con_leche;;
open Source_generated_domain_reading;;
open Source_parameter_specialization;;
let SOURCE_GENERATED_OPENING_READING = prove
 (`!n generated d xs result e ds tail.
   source_openPisAtFvars n generated d=SOME(xs,result) /\
   source_targetPiDomsWith xs e=SOME ds /\ source_instPisWith xs e=SOME tail /\
   source_fvarRange e<=d /\ source_bvarBound e=0 ==>
   source_readAt d e=source_mkPis(source_readFields d ds)(source_readAt(d+n)tail)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `xs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_targetPiDomsWith [] e=SOME ds` THEN
    UNDISCH_TAC `source_instPisWith [] e=SOME tail` THEN
    REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;SOURCE_INST_PIS_WITH;injectivity "option"] THEN
    REPEAT(DISCH_THEN(SUBST_ALL_TAC o SYM)) THEN
    REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_MK_PIS;ADD_CLAUSES];
    POP_ASSUM(LABEL_TAC "opening_IH")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_fvarRange e<=d` THEN
  UNDISCH_TAC `source_bvarBound e=0` THEN
  UNDISCH_TAC `source_instPisWith xs e=SOME tail` THEN
  UNDISCH_TAC `source_targetPiDomsWith xs e=SOME ds` THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;SOURCE_INST_PIS_WITH;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:kexpr list` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ds=CONS(a0:kexpr)rest` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1(EFVar d A)0 a1)<=SUC d /\
    source_bvarBound(source_inst1(EFVar d A)0 a1)=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_REFL] THEN ASM_REWRITE_TAC[LE];
      MP_TAC(SPECL[`a1:kexpr`;`EFVar d A`;`0`]SOURCE_BOUND_INSTANTIATE) THEN
      REWRITE_TAC[SOURCE_BVARBOUND] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM ONE];REWRITE_TAC[LE]]];ALL_TAC] THEN
  REMOVE_THEN "opening_IH"(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`result:kexpr`;
    `source_inst1(EFVar d A)0 a1`;`rest:kexpr list`;`tail:kexpr`]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`d:num`;`a0:kexpr`;`a1:kexpr`;`A:kexpr`]SOURCE_BOUNDED_PI_FRESH_READING) THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO;
    SOURCE_READ_FIELDS;SOURCE_MK_PIS;ADD_CLAUSES]);;
let source_generated_opening_reading_theorems=["SOURCE_GENERATED_OPENING_READING",SOURCE_GENERATED_OPENING_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED OPENING READING VERIFIED] %s\n%!" name)source_generated_opening_reading_theorems;;
