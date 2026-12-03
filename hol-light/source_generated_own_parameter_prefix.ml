(* Current-block classes retain the actual common parameter prefix and
   universe parameters through the two executed class-building loops. *)
open Con_leche;;
open Source_target_major;;
open Source_class_targets;;
open Source_lambda;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_class_records;;
open Source_class_argument_closure;;
open Source_generated_outside_seed_bounds;;
open Source_pass_major_openers;;
let SOURCE_TARGET_OWN_PARAMETER_PREFIX = prove
 (`!env p ctors pfvs fvs ty m. source_targetMajorOf env p ctors pfvs fvs ty=INR m /\
   ~(source_majorMember m=NONE) ==>
   source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)fvs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_MAJORMEMBER;distinctness "option"]) THEN
  ASM_REWRITE_TAC[SOURCE_MAJORLEVELS;SOURCE_MAJORARGS] THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_MAJORS_OWN_PREFIX = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(\m. ~(source_majorMember m=NONE) ==>
    source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)pfvs)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_OWN_PARAMETER_PREFIX]);;
let SOURCE_CLASSES_NFS_OWN_PREFIX = prove
 (`!ms r env p tys tbl out pfvs.
   ALL(\m. ~(source_majorMember m=NONE) ==>
    source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)pfvs)ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ~(source_majorMember m=NONE) ==>
    source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)pfvs)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_GENERATED_OWN_PREFIX = prove
 (`!r env genEnv p params ctors rd ms tys tbl out major.
   source_checkBlockClasses r env p params ctors=INR(rd,ms) /\
   source_classesNfs r genEnv p tys tbl ms=INR out /\ MEM major out /\ ~(source_majorMember major=NONE) ==>
   source_majorOpeners major=params /\ source_majorLevels major=MAP LParam(source_blockLps p) /\
   source_majorArgs major=source_take(source_bs_nP p)params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. source_majorOpeners m=params)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_OPENERS THEN
    MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;
      `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_BLOCK_CLASSES_OPENERS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;
      `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ~(source_majorMember m=NONE) ==>
    source_majorLevels m=MAP LParam(source_blockLps p) /\ source_majorArgs m=source_take(source_bs_nP p)params)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_OWN_PREFIX THEN
    MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`genEnv:kenv`;
      `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_checkBlockClasses r env p params ctors=INR(rd,ms)` THEN
    REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_OWN_PREFIX];ALL_TAC] THEN
  ASM_MESON_TAC[ALL_MEM]);;
let source_generated_own_parameter_prefix_theorems=[
 "SOURCE_TARGET_OWN_PARAMETER_PREFIX",SOURCE_TARGET_OWN_PARAMETER_PREFIX;
 "SOURCE_CLASS_MAJORS_OWN_PREFIX",SOURCE_CLASS_MAJORS_OWN_PREFIX;
 "SOURCE_CLASSES_NFS_OWN_PREFIX",SOURCE_CLASSES_NFS_OWN_PREFIX;
 "SOURCE_BLOCK_GENERATED_OWN_PREFIX",SOURCE_BLOCK_GENERATED_OWN_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED OWN PARAMETER PREFIX VERIFIED] %s\n%!" name)source_generated_own_parameter_prefix_theorems;;
