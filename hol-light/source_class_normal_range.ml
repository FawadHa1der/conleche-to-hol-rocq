(* Generator collection stages preserve original signature and selected
   normal-form closure, without changing which positivity records are read. *)
open Con_leche;;
open Source_class_input_closure;;
let SOURCE_TARGET_MAJOR_NFS_RANGE = prove
 (`!tbl n r env p tys pfvs us ds ctors out. ALL(\e. source_fvarRange(source_nfType e)<=n)tbl /\
   source_targetMajorNfs r env p tys pfvs us ds(ctors:(constant_val#num)list)tbl=INR out ==>
   ALL(\e. source_fvarRange(source_nfType e)<=n)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THENL
   [MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_ctor_nf list` then SUBST_ALL_TAC(SYM th) else failwith "normal output") THEN
  ASM_REWRITE_TAC[ALL] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL]) THEN ASM_MESON_TAC[]);;
let SOURCE_CLASSES_NFS_NORMALS_RANGE = prove
 (`!ms n r env p tys tbl out. ALL(\e. source_fvarRange(source_nfType e)<=n)tbl /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(\e. source_fvarRange(source_nfType e)<=n)(source_majorNfs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_NFS_RANGE]);;
let SOURCE_DEFAULT_CLASS_NORMALS_RANGE = prove
 (`!ms n. ALL(\m. ALL(\e. source_fvarRange(source_nfType e)<=n)(source_majorNfs m))ms ==>
   !c. ALL(\e. source_fvarRange(source_nfType e)<=n)(source_majorNfs(source_getDefault ms c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORNFS;ALL]]);;
let source_class_normal_range_theorems=[
 "SOURCE_TARGET_MAJOR_NFS_RANGE",SOURCE_TARGET_MAJOR_NFS_RANGE;
 "SOURCE_CLASSES_NFS_NORMALS_RANGE",SOURCE_CLASSES_NFS_NORMALS_RANGE;
 "SOURCE_DEFAULT_CLASS_NORMALS_RANGE",SOURCE_DEFAULT_CLASS_NORMALS_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS NORMAL RANGE VERIFIED] %s\n%!" name)source_class_normal_range_theorems;;
