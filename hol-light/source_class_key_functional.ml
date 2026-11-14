(* The actual class pipeline retains constructor identity by names. Stored
   containers derive identity from lookup; own constructors use the input guard. *)
open Con_leche;;
open Source_container_ctor_identity;;
let SOURCE_TARGET_MAJOR_CTOR_KEY_FUNCTIONAL = prove
 (`!env p ctors pfvs fvs ty m. ALL(source_keyFunctional(\ca. cv_name(FST ca)))ctors /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   source_keyFunctional(\ca. cv_name(FST ca))(source_majorCtors m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJORCTORS] THEN ASM_MESON_TAC[SOURCE_TARGET_CONTAINER_KEY_FUNCTIONAL;SOURCE_NTH_OPTION_ALL;PAIR]);;
let SOURCE_CLASS_MAJORS_CTOR_KEY_FUNCTIONAL = prove
 (`!keys r env p ctors pfvs ms. ALL(source_keyFunctional(\ca. cv_name(FST ca)))ctors /\
   source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(\m. source_keyFunctional(\ca. cv_name(FST ca))(source_majorCtors m))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_CTOR_KEY_FUNCTIONAL]);;
let SOURCE_BLOCK_CLASSES_CTOR_KEY_FUNCTIONAL = prove
 (`!r env p params ctors rd ms. ALL(source_keyFunctional(\ca. cv_name(FST ca)))ctors /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m. source_keyFunctional(\ca. cv_name(FST ca))(source_majorCtors m))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_CTOR_KEY_FUNCTIONAL]);;
let SOURCE_CLASSES_NFS_CTOR_KEY_FUNCTIONAL = prove
 (`!ms r env p tys tbl out. ALL(\m. source_keyFunctional(\ca. cv_name(FST ca))(source_majorCtors m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. source_keyFunctional(\ca. cv_name(FST ca))(source_majorCtors m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_CLASSES_CTORS_KEY_FUNCTIONAL = prove
 (`!targets r env p tys rd ms c out.
   ALL(\m. source_keyFunctional(\ca. cv_name(FST ca))(source_majorCtors m))targets /\
   source_classesCtors r env p tys rd ms c targets=INR out ==>
   ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_CLASS_CTORS_KEY_FUNCTIONAL]);;
let source_class_key_functional_theorems=[
 "SOURCE_TARGET_MAJOR_CTOR_KEY_FUNCTIONAL",SOURCE_TARGET_MAJOR_CTOR_KEY_FUNCTIONAL;
 "SOURCE_CLASS_MAJORS_CTOR_KEY_FUNCTIONAL",SOURCE_CLASS_MAJORS_CTOR_KEY_FUNCTIONAL;
 "SOURCE_BLOCK_CLASSES_CTOR_KEY_FUNCTIONAL",SOURCE_BLOCK_CLASSES_CTOR_KEY_FUNCTIONAL;
 "SOURCE_CLASSES_NFS_CTOR_KEY_FUNCTIONAL",SOURCE_CLASSES_NFS_CTOR_KEY_FUNCTIONAL;
 "SOURCE_CLASSES_CTORS_KEY_FUNCTIONAL",SOURCE_CLASSES_CTORS_KEY_FUNCTIONAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS KEY FUNCTIONAL VERIFIED] %s\n%!" name)source_class_key_functional_theorems;;
