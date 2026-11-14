(* Exact parameter-index bounds of actual class arguments, retained through
   normal-form lookup and supplied by the outside-class source guards. *)
open Con_leche;;
open Source_class_targets;;
open Source_rule_split;;
open Source_table_scope;;
let SOURCE_TARGET_MAJOR_ARGS_BOUNDS = prove
 (`!env p ctors pfvs fvs ty m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)fvs /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_take(source_bs_nP p)fvs)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_RULE_TAKE] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g -> let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJORARGS] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_CLASS_MAJORS_ARGS_BOUNDS = prove
 (`!keys r env p ctors pfvs ms. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)pfvs /\
   source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_ARGS_BOUNDS]);;
let SOURCE_CLASSES_NFS_ARGS_BOUNDS = prove
 (`!ms r env p tys tbl out. ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_CLASSES_ARGS_BOUNDS = prove
 (`!r env p params ctors rd ms. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)params /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_ARGS_BOUNDS]);;
let SOURCE_DEFAULT_CLASS_ARGS_BOUNDS = prove
 (`!ms p. ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))ms ==>
   !c. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs(source_getDefault ms c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];
    REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORARGS;ALL]]);;
let source_class_parameter_bounds_theorems=[
 "SOURCE_TARGET_MAJOR_ARGS_BOUNDS",SOURCE_TARGET_MAJOR_ARGS_BOUNDS;
 "SOURCE_CLASS_MAJORS_ARGS_BOUNDS",SOURCE_CLASS_MAJORS_ARGS_BOUNDS;
 "SOURCE_CLASSES_NFS_ARGS_BOUNDS",SOURCE_CLASSES_NFS_ARGS_BOUNDS;
 "SOURCE_BLOCK_CLASSES_ARGS_BOUNDS",SOURCE_BLOCK_CLASSES_ARGS_BOUNDS;
 "SOURCE_DEFAULT_CLASS_ARGS_BOUNDS",SOURCE_DEFAULT_CLASS_ARGS_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS PARAMETER BOUNDS VERIFIED] %s\n%!" name)source_class_parameter_bounds_theorems;;
