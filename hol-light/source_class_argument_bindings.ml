(* Exact parameter-variable bindings survive both executed class loops. *)
open Con_leche;;
open Source_class_key_known;;
open Source_class_argument_closure;;
open Source_class_input_closure;;
open Source_canonical_return_head;;
open Source_class_targets;;
open Source_target_major;;
open Source_rule_split;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_class_records;;
open Source_bound_variables;;
open Plain_rule;;
let SOURCE_TARGET_MAJOR_ARGS_KNOWN = prove
 (`!env p ctors pfvs fvs ty m vars.
   ALL(source_knownVariables vars)fvs /\ ALL(source_knownVariables vars)(getAppArgs ty) /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   ALL(source_knownVariables vars)(source_majorArgs m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `!n. ALL(source_knownVariables vars)(source_take n fvs) /\
   ALL(source_knownVariables vars)(source_take n(getAppArgs ty))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_RULE_TAKE] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g -> let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJORARGS] THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_MAJORS_ARGS_KNOWN = prove
 (`!keys r env p ctors params ms.
   ALL(source_knownVariables params)params /\
   ALL(\key. ALL(source_knownVariables params)(source_classArgs key))keys /\
   source_classMajors r env p ctors params keys=INR ms ==>
   ALL(\m. ALL(source_knownVariables params)(source_majorArgs m))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_MAJOR_ARGS_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`p:source_block_shape`;`ctors:((constant_val#num)list)list`;
     `params:kexpr list`;`params:kexpr list`;
     `mkAppN(EConst(source_classInd h)(source_classLevels h))(source_classArgs h)`] THEN
    ASM_REWRITE_TAC[SOURCE_MKAPPN_ARGS;getAppArgs;APPEND];
    ASM_MESON_TAC[]]);;
let SOURCE_CLASSES_NFS_ARGS_KNOWN = prove
 (`!ms r env p tys tbl out params.
   ALL(\m. ALL(source_knownVariables params)(source_majorArgs m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(source_knownVariables params)(source_majorArgs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_CLASSES_ARGS_KNOWN = prove
 (`!r env p params ctors rd ms.
   source_boundVariables params /\ source_bs_nP p=LENGTH params /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m. ALL(source_knownVariables params)(source_majorArgs m))ms`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\key. ALL(\e. source_bvarBound e=0 /\ source_knownVariables params e)(source_classArgs key))keys`
   ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[`source_classes rd`;`source_classKeyOf(source_bs_nP p)params`;
     `keys:source_class_key list`;`\key. ALL(\e. source_bvarBound e=0 /\ source_knownVariables params e)(source_classArgs key)`]
      SOURCE_RESULT_MAPM_ALL) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_CLASS_KEY_CHECKED_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`source_bs_nP p`;`x:source_class_key`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLASS_MAJORS_ARGS_KNOWN THEN
  MAP_EVERY EXISTS_TAC[`keys:source_class_key list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;
    `ctors:((constant_val#num)list)list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_SELF];
    ASM_MESON_TAC[ALL_MEM]]);;
let source_class_argument_bindings_theorems=[
 "SOURCE_TARGET_MAJOR_ARGS_KNOWN",SOURCE_TARGET_MAJOR_ARGS_KNOWN;
 "SOURCE_CLASS_MAJORS_ARGS_KNOWN",SOURCE_CLASS_MAJORS_ARGS_KNOWN;
 "SOURCE_CLASSES_NFS_ARGS_KNOWN",SOURCE_CLASSES_NFS_ARGS_KNOWN;
 "SOURCE_BLOCK_CLASSES_ARGS_KNOWN",SOURCE_BLOCK_CLASSES_ARGS_KNOWN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS ARGUMENT BINDINGS VERIFIED] %s\n%!" name)source_class_argument_bindings_theorems;;
