(* Every class uses either the accepted own constructors or constructors
   retrieved from the scoped stored environment. *)
open Con_leche;;
open Source_container_signature_closure;;
open Source_class_input_closure;;
let SOURCE_TARGET_CONTAINER_TYPES_RANGE = prove
 (`!env ind np cs. source_envScoped env /\ source_targetCtorsOf env ind=SOME(np,cs) ==>
   ALL(\ca. source_fvarRange(cv_type(FST ca))=0)cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `ca:constant_val#num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`ind:kname`;`np:num`;`cs:(constant_val#num)list`;`ca:constant_val#num`]SOURCE_TARGET_CONTAINER_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `ci:constant_info`
    (X_CHOOSE_THEN `entry:constant_val#num#num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FST(ca:constant_val#num)=toConstantVal ci` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTOR_ENTRY_VALUE];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS]);;
let SOURCE_TARGET_MAJOR_CTOR_RANGE = prove
 (`!env p ctors pfvs fvs ty m. source_envScoped env /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0))ctors /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJORCTORS] THEN ASM_MESON_TAC[SOURCE_TARGET_CONTAINER_TYPES_RANGE;SOURCE_NTH_OPTION_ALL;PAIR]);;
let SOURCE_CLASS_MAJORS_CTOR_RANGE = prove
 (`!keys r env p ctors pfvs ms. source_envScoped env /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0))ctors /\
   source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(\m. ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_CTOR_RANGE]);;
let SOURCE_BLOCK_CLASSES_CTOR_RANGE = prove
 (`!r env p params ctors rd ms. source_envScoped env /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0))ctors /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m. ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_CTOR_RANGE]);;
let SOURCE_CLASSES_NFS_CTOR_RANGE = prove
 (`!ms r env p tys tbl out. ALL(\m. ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let source_class_ctor_scope_theorems=[
 "SOURCE_TARGET_CONTAINER_TYPES_RANGE",SOURCE_TARGET_CONTAINER_TYPES_RANGE;
 "SOURCE_TARGET_MAJOR_CTOR_RANGE",SOURCE_TARGET_MAJOR_CTOR_RANGE;
 "SOURCE_CLASS_MAJORS_CTOR_RANGE",SOURCE_CLASS_MAJORS_CTOR_RANGE;
 "SOURCE_BLOCK_CLASSES_CTOR_RANGE",SOURCE_BLOCK_CLASSES_CTOR_RANGE;
 "SOURCE_CLASSES_NFS_CTOR_RANGE",SOURCE_CLASSES_NFS_CTOR_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS CTOR SCOPE VERIFIED] %s\n%!" name)source_class_ctor_scope_theorems;;
