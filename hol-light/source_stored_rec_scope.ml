(* Runtime prefix and major metadata are derived from the two accepted,
   position-aligned generated-recursion loops. *)
open Con_leche;;
open Source_rec_indices;;
open Source_nested_pins;;
open Source_table_scope;;
let SOURCE_STORED_REC_LAYOUT = prove
 (`!r env envR p g incoming classes gens out recOf i q.
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens classes=INR out /\ source_nthOption out i=SOME q ==>
   source_rulePrefixAt p i=source_genNumParams g+LENGTH(source_genSlots g) /\
   source_majorIdxAt p i=source_rulePrefixAt p i+source_majorNumIndices(FST(SND(q:constant_val#source_target_major#kexpr list)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?c. source_nthOption gens i=SOME(FST(q:constant_val#source_target_major#kexpr list)) /\ source_nthOption classes i=SOME c /\
   FST(SND(q:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`
   (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[SOURCE_CLASS_RECS_RULES_INDEX];ALL_TAC] THEN
  SUBGOAL_THEN `?rc cvi c'. source_nthOption(source_bs_recs p)i=SOME rc /\ source_nthOption incoming i=SOME cvi /\
   source_nthOption classes i=SOME c' /\ source_classRecTyOk r env g(source_blockK p)rc cvi c'=INR(FST(q:constant_val#source_target_major#kexpr list))`
   (X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cvi:constant_val`(X_CHOOSE_THEN `c':num` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_CLASS_REC_TYPES_INDEX];ALL_TAC] THEN
  SUBGOAL_THEN `(c':num)=c` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_blockRecAt p i=rc` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_bs_recs p)i=SOME rc` THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_BLOCK_REC_AT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_BLOCK_RULE_PREFIX;SOURCE_BLOCK_MAJOR_INDEX] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`source_blockK p`;`rc:source_rec_shape`;`cvi:constant_val`;`c:num`;`FST(q:constant_val#source_target_major#kexpr list)`]SOURCE_CLASS_REC_TYPE_LAYOUT) THEN ASM_REWRITE_TAC[]);;
let SOURCE_STORED_REC_BOUNDS = prove
 (`!r env envR p g incoming classes gens out recOf i q.
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens classes=INR out /\ source_nthOption out i=SOME q ==>
   source_genNumParams g<=source_rulePrefixAt p i /\ source_rulePrefixAt p i<=source_majorIdxAt p i+1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`envR:kenv`;`p:source_block_shape`;`g:source_class_gen`;
   `incoming:constant_val list`;`classes:num list`;`gens:constant_val list`;`out:(constant_val#source_target_major#kexpr list)list`;
   `recOf:num->kname option`;`i:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_STORED_REC_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[LE_ADD];
   MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_majorIdxAt p i` THEN
   CONJ_TAC THENL [ASM_REWRITE_TAC[LE_ADD];REWRITE_TAC[LE_ADD]]]);;
let SOURCE_DEFAULT_MAJOR_SCOPE = prove
 (`!np ms c. ALL(source_majorParamScope np)ms ==>
   source_majorParamScope np(source_getDefault ms c source_defaultMajor)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];
    REWRITE_TAC[SOURCE_MAJOR_PARAM_SCOPE;SOURCE_DEFAULT_MAJOR;SOURCE_MAJORMEMBER;SOURCE_MAJORARGS;ALL]]);;
let SOURCE_ACCEPTED_STORED_PINS = prove
 (`!r env envR p g incoming classes gens out recOf i q find.
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens classes=INR out /\ source_nthOption out i=SOME q /\
   ALL(source_majorParamScope(source_genNumParams g))(source_genClasses g) ==>
   !rl ls pins. MEM rl(source_tgtStoredRules find(FST(q:constant_val#source_target_major#kexpr list))(source_rulePrefixAt p i)(FST(SND(q:constant_val#source_target_major#kexpr list)))(SND(SND(q:constant_val#source_target_major#kexpr list)))) /\
   rr_fire rl=FireNested ls pins ==> source_pinsScoped(source_rulePrefixAt p i)pins`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TGT_STORED_PINS_SCOPE THEN
  EXISTS_TAC `source_genNumParams g` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `?c. FST(SND(q:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`
     (X_CHOOSE_THEN `c:num` SUBST1_TAC) THENL
     [ASM_MESON_TAC[SOURCE_CLASS_RECS_RULES_INDEX];ASM_MESON_TAC[SOURCE_DEFAULT_MAJOR_SCOPE]];
    ASM_MESON_TAC[SOURCE_STORED_REC_BOUNDS]]);;
let source_stored_rec_scope_theorems=[
 "SOURCE_STORED_REC_LAYOUT",SOURCE_STORED_REC_LAYOUT;
 "SOURCE_STORED_REC_BOUNDS",SOURCE_STORED_REC_BOUNDS;
 "SOURCE_DEFAULT_MAJOR_SCOPE",SOURCE_DEFAULT_MAJOR_SCOPE;
 "SOURCE_ACCEPTED_STORED_PINS",SOURCE_ACCEPTED_STORED_PINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STORED REC SCOPE VERIFIED] %s\n%!" name)source_stored_rec_scope_theorems;;
