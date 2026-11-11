(* Auxiliary firing pins come from the actual target-reader guards and are
   closed by the same descending prefix abstraction used by the installer. *)
open Con_leche;;
open Source_frame;;
open Source_class_targets;;
open Source_rec_store;;
open Source_rule_scope;;
let SOURCE_ABSTRACT_TOP_RANGE = prove
 (`!e k c. source_fvarRange e<=SUC k ==> source_fvarRange(source_abstract1 k c e)<=k`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_ABSTRACT1;UC_MAX_LE;LE_0;LE_SUC] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE;LE_0;UC_MAX_LE;LE_SUC_LT] THEN ASM_MESON_TAC[LE_LT]);;
let SOURCE_ABSTRACT_PREFIX_SCOPE = prove
 (`!k c e. source_fvarRange e<=k /\ source_bvarBound e<=c ==>
   source_fvarRange(source_abstractPrefix k c e)=0 /\ source_bvarBound(source_abstractPrefix k c e)<=c+k`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_ABSTRACT_PREFIX;ADD_CLAUSES;LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ABSTRACT_PREFIX] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_fvarRange(source_abstract1 k c e)<=k /\ source_bvarBound(source_abstract1 k c e)<=SUC c`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ABSTRACT_TOP_RANGE;SOURCE_ABSTRACT_BOUND];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC c`;`source_abstract1 k c e`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_MAJOR_PARAM_SCOPE = new_definition
 `source_majorParamScope np m <=> source_majorMember m=NONE ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=np)(source_majorArgs m)`;;
let SOURCE_TARGET_MAJOR_SCOPE = prove
 (`!env p ctors pfvs fvs ty m. source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   source_majorParamScope(source_bs_nP p)m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;SOURCE_MAJOR_PARAM_SCOPE;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g -> let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_MAJORMEMBER;SOURCE_MAJORARGS;distinctness "option"]) THEN
  ASM_REWRITE_TAC[SOURCE_MAJORARGS] THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_MAJORS_SCOPE = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(source_majorParamScope(source_bs_nP p))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_SCOPE]);;
let SOURCE_BLOCK_CLASSES_SCOPE = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(source_majorParamScope(source_bs_nP p))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_SCOPE]);;
let SOURCE_CLASSES_NFS_SCOPE = prove
 (`!ms r env p tys tbl out np. ALL(source_majorParamScope np)ms /\
   source_classesNfs r env p tys tbl ms=INR out ==> ALL(source_majorParamScope np)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_MAJOR_PARAM_SCOPE;SOURCE_MAJOR_WITH_NFS_FIELDS];ASM_MESON_TAC[]]);;
let SOURCE_SUM_RULES_PLAIN = prove
 (`!cs rhss find recName np. ALL(\rl. rr_fire rl=FirePlain)(source_sumRules find recName np cs rhss)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SUM_RULES;ALL] THEN
  STRUCT_CASES_TAC(ISPEC `rhss:kexpr list`(cases "list")) THEN ASM_REWRITE_TAC[ALL;rr_fire]);;
let SOURCE_TGT_STORED_PINS_SCOPE = prove
 (`!find cv rp m rhss np. source_majorParamScope np m /\ np<=rp ==>
   !rl ls pins. MEM rl(source_tgtStoredRules find cv rp m rhss) /\ rr_fire rl=FireNested ls pins ==>
    source_pinsScoped rp pins`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_PARAM_SCOPE;SOURCE_TGT_STORED_RULES;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN REWRITE_TAC[] THENL
   [STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r0:rec_rule` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    SUBGOAL_THEN `pins=MAP(source_abstractPrefix rp 0)(source_majorArgs m)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `rr_fire rl=FireNested ls pins` THEN
      ASM_REWRITE_TAC[rr_fire;SOURCE_AUX_RULE_FIRE;injectivity "rec_fire"] THEN MESON_TAC[];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_PINS_SCOPED;ALL_MAP;o_DEF;GSYM ALL_MEM] THEN
    X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_bvarBound e=0 /\ source_fvarRange e<=np` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    MP_TAC(SPECL[`rp:num`;`0`;`e:kexpr`]SOURCE_ABSTRACT_PREFIX_SCOPE) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL] THEN ASM_MESON_TAC[LE_TRANS];
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `rr_fire rl=FirePlain` ASSUME_TAC THENL
     [MP_TAC(SPECL[`source_majorCtors m`;`rhss:kexpr list`;`find:kname->constant_info option`;`cv_name cv`;`source_majorNumParams m`]SOURCE_SUM_RULES_PLAIN) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `rl:rec_rule`) THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[distinctness "rec_fire"]]]);;
let source_nested_pins_theorems=[
 "SOURCE_ABSTRACT_TOP_RANGE",SOURCE_ABSTRACT_TOP_RANGE;
 "SOURCE_ABSTRACT_PREFIX_SCOPE",SOURCE_ABSTRACT_PREFIX_SCOPE;
 "SOURCE_TARGET_MAJOR_SCOPE",SOURCE_TARGET_MAJOR_SCOPE;
 "SOURCE_CLASS_MAJORS_SCOPE",SOURCE_CLASS_MAJORS_SCOPE;
 "SOURCE_BLOCK_CLASSES_SCOPE",SOURCE_BLOCK_CLASSES_SCOPE;
 "SOURCE_CLASSES_NFS_SCOPE",SOURCE_CLASSES_NFS_SCOPE;
 "SOURCE_SUM_RULES_PLAIN",SOURCE_SUM_RULES_PLAIN;
 "SOURCE_TGT_STORED_PINS_SCOPE",SOURCE_TGT_STORED_PINS_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NESTED PINS VERIFIED] %s\n%!" name)source_nested_pins_theorems;;
