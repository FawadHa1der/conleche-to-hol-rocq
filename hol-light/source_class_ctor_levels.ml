(* The executed major reader uses exactly the same universe vector for
   its constructor and carrier. Own-member equality uses checked block
   level names, not only the length of the two parameter lists. *)
open Con_leche;;
open Source_class_stored_telescope;;
open Source_class_input_closure;;
let SOURCE_MAJOR_CTOR_LEVELS = new_definition
 `source_majorCtorLevels m <=> !ca. MEM ca(source_majorCtors m) ==>
   source_targetCtorLevels m(FST ca)=source_majorLevels m`;;
let SOURCE_TARGET_MAJOR_CTOR_LEVELS = prove
 (`!env p ctors pfvs fvs ty m.
   ALL(ALL(\ca:constant_val#num. cv_lparams(FST ca)=source_blockLps p))ctors /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==> source_majorCtorLevels m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJOR_CTOR_LEVELS;SOURCE_TARGET_CTOR_LEVELS;SOURCE_MAJORCTORS;SOURCE_MAJORMEMBER;SOURCE_MAJORLEVELS] THEN
  ASM_MESON_TAC[SOURCE_NTH_OPTION_ALL;ALL_MEM]);;
let SOURCE_CLASS_MAJORS_CTOR_LEVELS = prove
 (`!keys r env p ctors pfvs ms.
   ALL(ALL(\ca:constant_val#num. cv_lparams(FST ca)=source_blockLps p))ctors /\
   source_classMajors r env p ctors pfvs keys=INR ms ==> ALL source_majorCtorLevels ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_CTOR_LEVELS]);;
let SOURCE_BLOCK_CLASSES_CTOR_LEVELS = prove
 (`!r env p params ctors rd ms.
   ALL(ALL(\ca:constant_val#num. cv_lparams(FST ca)=source_blockLps p))ctors /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==> ALL source_majorCtorLevels ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_CTOR_LEVELS]);;
let SOURCE_MAJOR_WITH_NFS_CTOR_LEVELS = prove
 (`!m es. source_majorCtorLevels(source_majorWithNfs m es) <=> source_majorCtorLevels m`,
  REWRITE_TAC[SOURCE_MAJOR_CTOR_LEVELS;SOURCE_TARGET_CTOR_LEVELS;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_CTOR_LEVELS = prove
 (`!ms r env p tys tbl out. ALL source_majorCtorLevels ms /\
   source_classesNfs r env p tys tbl ms=INR out ==> ALL source_majorCtorLevels out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_CTOR_LEVELS] THEN ASM_MESON_TAC[]);;
let SOURCE_DEFAULT_CLASS_CTOR_LEVELS = prove
 (`!ms c ca. ALL source_majorCtorLevels ms /\
   MEM ca(source_majorCtors(source_getDefault ms c source_defaultMajor)) ==>
   source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST ca)=
    source_majorLevels(source_getDefault ms c source_defaultMajor)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL;SOURCE_MAJOR_CTOR_LEVELS];
    REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORCTORS;MEM]]);;
let source_class_ctor_levels_theorems=[
 "SOURCE_TARGET_MAJOR_CTOR_LEVELS",SOURCE_TARGET_MAJOR_CTOR_LEVELS;
 "SOURCE_CLASS_MAJORS_CTOR_LEVELS",SOURCE_CLASS_MAJORS_CTOR_LEVELS;
 "SOURCE_BLOCK_CLASSES_CTOR_LEVELS",SOURCE_BLOCK_CLASSES_CTOR_LEVELS;
 "SOURCE_MAJOR_WITH_NFS_CTOR_LEVELS",SOURCE_MAJOR_WITH_NFS_CTOR_LEVELS;
 "SOURCE_CLASSES_NFS_CTOR_LEVELS",SOURCE_CLASSES_NFS_CTOR_LEVELS;
 "SOURCE_DEFAULT_CLASS_CTOR_LEVELS",SOURCE_DEFAULT_CLASS_CTOR_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS CTOR LEVELS VERIFIED] %s\n%!" name)source_class_ctor_levels_theorems;;
