(* Align the actual generated type and rule loops by their list positions.
   This prevents a stored prefix/major index from being justified by an
   unrelated accepted recursor elsewhere in the batch. *)
open Con_leche;;
open Source_rec_typecheck;;
open Source_rec_rulecheck;;
open Source_canonical_context;;
let SOURCE_CLASS_REC_TYPE_LAYOUT = prove
 (`!r env g k rc cvi c cvg. source_classRecTyOk r env g k rc cvi c=INR cvg ==>
   source_rs_rP rc=source_genNumParams g+LENGTH(source_genSlots g) /\
   source_rs_mI rc=source_rs_rP rc+source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`,
  REWRITE_TAC[SOURCE_CLASS_REC_TY_OK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_CLASS_REC_TYPES_INDEX = prove
 (`!rcs r env g k cvs cs gens j cv. source_classRecTysOk r env g k rcs cvs cs=INR gens /\
   source_nthOption gens j=SOME cv ==> ?rc cvi c.
   source_nthOption rcs j=SOME rc /\ source_nthOption cvs j=SOME cvi /\ source_nthOption cs j=SOME c /\
   source_classRecTyOk r env g k rc cvi c=INR cv`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  UNDISCH_TAC `CONS(x:constant_val)x'=gens` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)(SPEC `j:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS;injectivity "option"]) THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_CONS];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS] THEN ASM_MESON_TAC[]]);;
let SOURCE_CLASS_RECS_RULES_INDEX = prove
 (`!cvs cs r envT envR g recOf out j q. source_classRecsRulesOk r envT envR g recOf cvs cs=INR out /\
   source_nthOption out j=SOME q ==> ?c.
   source_nthOption cvs j=SOME(FST q) /\ source_nthOption cs j=SOME c /\
   FST(SND q)=source_getDefault(source_genClasses g)c source_defaultMajor`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let a,b=dest_eq(concl th) in if b=`out:(constant_val#source_target_major#kexpr list)list`
   then SUBST_ALL_TAC(SYM th) else failwith "output list") THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)(SPEC `j:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS;injectivity "option"]) THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_CONS;FST;SND];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS] THEN ASM_MESON_TAC[]]);;
let source_rec_indices_theorems=[
 "SOURCE_CLASS_REC_TYPE_LAYOUT",SOURCE_CLASS_REC_TYPE_LAYOUT;
 "SOURCE_CLASS_REC_TYPES_INDEX",SOURCE_CLASS_REC_TYPES_INDEX;
 "SOURCE_CLASS_RECS_RULES_INDEX",SOURCE_CLASS_RECS_RULES_INDEX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC INDICES VERIFIED] %s\n%!" name)source_rec_indices_theorems;;
