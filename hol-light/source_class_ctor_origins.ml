(* The actual major reader chooses either current checked rows or prior
   constructor lookups; that origin survives class normalization. *)
open Con_leche;;
open Source_ctor_origin_identity;;
open Source_class_input_closure;;
let SOURCE_CTOR_ORIGIN_ROOT_ROWS = prove
 (`!env css. ALL(ALL(source_ctorOrigin env css))css`,
  REWRITE_TAC[GSYM ALL_MEM;SOURCE_CTOR_ORIGIN;SOURCE_FLAT_MEMBER] THEN MESON_TAC[]);;
let SOURCE_TARGET_MAJOR_CTOR_ORIGINS = prove
 (`!env p ctors pfvs fvs ty m.
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   ALL(source_ctorOrigin env ctors)(source_majorCtors m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(ALL(source_ctorOrigin env ctors))ctors` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_CTOR_ORIGIN_ROOT_ROWS];ALL_TAC] THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJORCTORS] THENL
   [REWRITE_TAC[GSYM ALL_MEM;SOURCE_CTOR_ORIGIN] THEN ASM_MESON_TAC[SOURCE_TARGET_CONTAINER_RECORDED;PAIR];
    ASM_MESON_TAC[SOURCE_NTH_OPTION_ALL]]);;
let SOURCE_CLASS_MAJORS_CTOR_ORIGINS = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(\m. ALL(source_ctorOrigin env ctors)(source_majorCtors m))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_CTOR_ORIGINS]);;
let SOURCE_BLOCK_CLASSES_CTOR_ORIGINS = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m. ALL(source_ctorOrigin env ctors)(source_majorCtors m))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_CTOR_ORIGINS]);;
let SOURCE_CLASSES_NFS_CTOR_ORIGINS = prove
 (`!ms r env p tys tbl out css.
   ALL(\m. ALL(source_ctorOrigin env css)(source_majorCtors m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(source_ctorOrigin env css)(source_majorCtors m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_DEFAULT_CLASS_CTOR_ORIGINS = prove
 (`!ms env css. ALL(\m. ALL(source_ctorOrigin env css)(source_majorCtors m))ms ==>
   !c. ALL(source_ctorOrigin env css)(source_majorCtors(source_getDefault ms c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORCTORS;ALL]]);;
let source_class_ctor_origins_theorems=[
 "SOURCE_CTOR_ORIGIN_ROOT_ROWS",SOURCE_CTOR_ORIGIN_ROOT_ROWS;
 "SOURCE_TARGET_MAJOR_CTOR_ORIGINS",SOURCE_TARGET_MAJOR_CTOR_ORIGINS;
 "SOURCE_CLASS_MAJORS_CTOR_ORIGINS",SOURCE_CLASS_MAJORS_CTOR_ORIGINS;
 "SOURCE_BLOCK_CLASSES_CTOR_ORIGINS",SOURCE_BLOCK_CLASSES_CTOR_ORIGINS;
 "SOURCE_CLASSES_NFS_CTOR_ORIGINS",SOURCE_CLASSES_NFS_CTOR_ORIGINS;
 "SOURCE_DEFAULT_CLASS_CTOR_ORIGINS",SOURCE_DEFAULT_CLASS_CTOR_ORIGINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS CTOR ORIGINS VERIFIED] %s\n%!" name)source_class_ctor_origins_theorems;;
