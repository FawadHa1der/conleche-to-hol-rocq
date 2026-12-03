(* Actual class constructor tables contain either the already checked
   own signatures or real historical stored constructors. *)
open Con_leche;;
open Source_inference;;
open Source_class_records;;
open Source_class_input_closure;;
open Source_container_signature_closure;;
open Source_class_signature_closure;;
open Source_class_targets;;
open Source_target_major;;
open Source_resolution_stored;;
open Source_declaration_checks;;
open Source_lambda;;
open Source_block_telescope;;
open Source_identity_syntax;;
let SOURCE_CLASS_CTORS_RESOLVED = new_definition
 `source_classCtorsResolved env m <=> ALL(\ca. source_constsResolve env(cv_type(FST ca)))(source_majorCtors m)`;;
let SOURCE_TARGET_CONTAINER_TYPES_RESOLVED = prove
 (`!env ind np cs. source_storedResolved env env /\ source_targetCtorsOf env ind=SOME(np,cs) ==>
   ALL(\ca. source_constsResolve env(cv_type(FST ca)))cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `ca:constant_val#num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`ind:kname`;`np:num`;`cs:(constant_val#num)list`;`ca:constant_val#num`]SOURCE_TARGET_CONTAINER_ENTRIES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `ci:constant_info`
    (X_CHOOSE_THEN `entry:constant_val#num#num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FST(ca:constant_val#num)=toConstantVal ci` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTOR_ENTRY_VALUE];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`env:kenv`;`name:kname`;`ci:constant_info`]SOURCE_STORED_RESOLVED_LOOKUP) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_INFO_RESOLVED] THEN SIMP_TAC[]]);;
let SOURCE_TARGET_MAJOR_CTORS_RESOLVED = prove
 (`!env p ctors pfvs fvs ty m. source_storedResolved env env /\
   ALL(ALL(\ca. source_constsResolve env(cv_type(FST ca))))ctors /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   source_classCtorsResolved env m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTORS_RESOLVED] THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJORCTORS] THENL
   [ASM_MESON_TAC[SOURCE_TARGET_CONTAINER_TYPES_RESOLVED;PAIR];
    ASM_MESON_TAC[SOURCE_NTH_OPTION_ALL]]);;
let SOURCE_CLASS_MAJORS_CTORS_RESOLVED = prove
 (`!keys r env p ctors pfvs ms. source_storedResolved env env /\ ALL(ALL(\ca. source_constsResolve env(cv_type(FST ca))))ctors /\
   source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(source_classCtorsResolved env)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_CTORS_RESOLVED]);;
let SOURCE_BLOCK_CLASS_CTORS_RESOLVED = prove
 (`!r env p params ctors rd ms. source_storedResolved env env /\ ALL(ALL(\ca. source_constsResolve env(cv_type(FST ca))))ctors /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(source_classCtorsResolved env)ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_CTORS_RESOLVED]);;
let SOURCE_MAJOR_WITH_NFS_CTORS_RESOLVED = prove
 (`!m es env. source_classCtorsResolved env(source_majorWithNfs m es) <=> source_classCtorsResolved env m`,
  REWRITE_TAC[SOURCE_CLASS_CTORS_RESOLVED;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_CTORS_RESOLVED = prove
 (`!ms r env p tys tbl out support. ALL(source_classCtorsResolved support)ms /\
   source_classesNfs r env p tys tbl ms=INR out ==> ALL(source_classCtorsResolved support)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_CTORS_RESOLVED] THEN ASM_MESON_TAC[]);;
let source_class_ctor_type_resolution_theorems=[
 "SOURCE_TARGET_CONTAINER_TYPES_RESOLVED",SOURCE_TARGET_CONTAINER_TYPES_RESOLVED;
 "SOURCE_TARGET_MAJOR_CTORS_RESOLVED",SOURCE_TARGET_MAJOR_CTORS_RESOLVED;
 "SOURCE_CLASS_MAJORS_CTORS_RESOLVED",SOURCE_CLASS_MAJORS_CTORS_RESOLVED;
 "SOURCE_BLOCK_CLASS_CTORS_RESOLVED",SOURCE_BLOCK_CLASS_CTORS_RESOLVED;
 "SOURCE_MAJOR_WITH_NFS_CTORS_RESOLVED",SOURCE_MAJOR_WITH_NFS_CTORS_RESOLVED;
 "SOURCE_CLASSES_NFS_CTORS_RESOLVED",SOURCE_CLASSES_NFS_CTORS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS CTOR TYPE RESOLUTION VERIFIED] %s\n%!" name)source_class_ctor_type_resolution_theorems;;
