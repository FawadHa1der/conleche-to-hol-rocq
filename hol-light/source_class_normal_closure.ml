(* Generator collection stages preserve original signature and selected
   normal-form closure, without changing which positivity records are read. *)
open Con_leche;;
open Source_class_input_closure;;
let SOURCE_TARGET_MAJOR_NFS_CLOSED = prove
 (`!tbl r env p tys pfvs us ds ctors out. ALL(\e. source_bvarBound(source_nfType e)=0)tbl /\
   source_targetMajorNfs r env p tys pfvs us ds(ctors:(constant_val#num)list)tbl=INR out ==>
   ALL(\e. source_bvarBound(source_nfType e)=0)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THENL
   [MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_ctor_nf list` then SUBST_ALL_TAC(SYM th) else failwith "normal output") THEN
  ASM_REWRITE_TAC[ALL] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL]) THEN ASM_MESON_TAC[]);;
let SOURCE_CLASSES_NFS_NORMALS_CLOSED = prove
 (`!ms r env p tys tbl out. ALL(\e. source_bvarBound(source_nfType e)=0)tbl /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(\e. source_bvarBound(source_nfType e)=0)(source_majorNfs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_NFS_CLOSED]);;
let SOURCE_DEFAULT_CLASS_NORMALS_CLOSED = prove
 (`!ms. ALL(\m. ALL(\e. source_bvarBound(source_nfType e)=0)(source_majorNfs m))ms ==>
   !c. ALL(\e. source_bvarBound(source_nfType e)=0)(source_majorNfs(source_getDefault ms c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORNFS;ALL]]);;
let SOURCE_CLASS_FORMER_TYPES_CLOSED = prove
 (`!env cvs ms tys. source_envScoped env /\ ALL(\cv. source_bvarBound(cv_type cv)=0)cvs /\
   ALL(source_classInputClosed(LENGTH cvs))ms /\ source_resultMapM(source_classFormerTy env cvs)ms=INR tys ==>
   ALL(\e. source_bvarBound e=0)tys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL[`ms:source_target_major list`;`source_classFormerTy env cvs`;`tys:kexpr list`;
    `\e. source_bvarBound e=0`]SOURCE_RESULT_MAPM_ALL) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`m:source_target_major`;`ty:kexpr`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASS_FORMER_TY_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cvs:constant_val list`;`m:source_target_major`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_CLASS_INPUT_CLOSED]);;
let SOURCE_CLASS_CTORS_TYPES_CLOSED = prove
 (`!r env p tys rd ms c cs out.
   ALL(\ca. source_bvarBound(cv_type(FST ca))=0)cs /\
   ALL(\e. source_bvarBound e=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   ALL(\e. source_bvarBound(source_nfType e)=0)(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\
   source_classCtorsOf r env p tys rd ms c cs=INR out ==>
   ALL(\x. source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTORS_OF] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL[`cs:(constant_val#num)list`;`source_classCtorOf r env p tys rd ms c`;`out:source_class_ctor list`;
    `\x. source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0`]SOURCE_RESULT_MAPM_ALL) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`ca:constant_val#num`;`x:source_class_ctor`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASS_CTOR_SIGNATURES_CLOSED THEN MAP_EVERY EXISTS_TAC[
   `r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`c:num`;`ca:constant_val#num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_CLASSES_CTORS_TYPES_CLOSED = prove
 (`!targets r env p tys rd ms c out.
   ALL(\m. ALL(\ca. source_bvarBound(cv_type(FST ca))=0)(source_majorCtors m))targets /\
   (!i. ALL(\e. source_bvarBound e=0)(source_majorArgs(source_getDefault ms i source_defaultMajor))) /\
   (!i. ALL(\e. source_bvarBound(source_nfType e)=0)(source_majorNfs(source_getDefault ms i source_defaultMajor))) /\
   source_classesCtors r env p tys rd ms c targets=INR out ==>
   ALL(ALL(\x. source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_CLASS_CTORS_TYPES_CLOSED]);;
let source_class_normal_closure_theorems=[
 "SOURCE_TARGET_MAJOR_NFS_CLOSED",SOURCE_TARGET_MAJOR_NFS_CLOSED;
 "SOURCE_CLASSES_NFS_NORMALS_CLOSED",SOURCE_CLASSES_NFS_NORMALS_CLOSED;
 "SOURCE_DEFAULT_CLASS_NORMALS_CLOSED",SOURCE_DEFAULT_CLASS_NORMALS_CLOSED;
 "SOURCE_CLASS_FORMER_TYPES_CLOSED",SOURCE_CLASS_FORMER_TYPES_CLOSED;
 "SOURCE_CLASS_CTORS_TYPES_CLOSED",SOURCE_CLASS_CTORS_TYPES_CLOSED;
 "SOURCE_CLASSES_CTORS_TYPES_CLOSED",SOURCE_CLASSES_CTORS_TYPES_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS NORMAL CLOSURE VERIFIED] %s\n%!" name)source_class_normal_closure_theorems;;
