(* Class matching selects existing normalized records. Their execution
   witnesses survive filtering and the actual generated class assembly. *)
open Con_leche;;
open Source_nf_pass_execution;;
open Source_class_input_closure;;
let SOURCE_TARGET_MAJOR_NFS_ALL = prove
 (`!tbl P r env p tys pfvs us ds ctors out. ALL(P:source_nest_ctor_nf->bool)tbl /\
   source_targetMajorNfs r env p tys pfvs us ds(ctors:(constant_val#num)list)tbl=INR out ==> ALL P out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THENL
   [MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_ctor_nf list` then SUBST_ALL_TAC(SYM th) else failwith "normal output") THEN
  ASM_REWRITE_TAC[ALL] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL]) THEN ASM_MESON_TAC[]);;
let SOURCE_CLASSES_NFS_NORMALS_ALL = prove
 (`!ms P r env p tys tbl out. ALL(P:source_nest_ctor_nf->bool)tbl /\
   source_classesNfs r env p tys tbl ms=INR out ==> ALL(\m. ALL P(source_majorNfs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_NFS_ALL]);;
let SOURCE_DEFAULT_CLASS_NORMALS_ALL = prove
 (`!ms P. ALL(\m. ALL(P:source_nest_ctor_nf->bool)(source_majorNfs m))ms ==>
   !c. ALL P(source_majorNfs(source_getDefault ms c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORNFS;ALL]]);;
let SOURCE_BLOCK_PASS_SELECTED_NF_EXECUTION = prove
 (`!r fe p isRec q tys ms c name entry.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r(source_flattenEnv(source_passEnv q))(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   MEM entry(FILTER(\e. source_nfCtor e=name)(source_majorNfs(source_getDefault ms c source_defaultMajor))) ==>
   ?ctx holes.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    source_nfExecution r(source_flattenEnv(source_passEnv q))ctx entry`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_EXECUTED_TABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`source_passClasses q`;`source_nfExecution r(source_flattenEnv(source_passEnv q))ctx`;
    `r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_passShape q`;`tys:kexpr list`;
    `source_passTable q`;`ms:source_target_major list`]SOURCE_CLASSES_NFS_NORMALS_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_nfExecution r(source_flattenEnv(source_passEnv q))ctx)
    (source_majorNfs(source_getDefault ms c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ms:source_target_major list`;`source_nfExecution r(source_flattenEnv(source_passEnv q))ctx`]
      SOURCE_DEFAULT_CLASS_NORMALS_ALL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:num`) THEN REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MEM_FILTER;ALL_MEM]);;
let source_nf_class_execution_theorems=[
 "SOURCE_TARGET_MAJOR_NFS_ALL",SOURCE_TARGET_MAJOR_NFS_ALL;
 "SOURCE_CLASSES_NFS_NORMALS_ALL",SOURCE_CLASSES_NFS_NORMALS_ALL;
 "SOURCE_DEFAULT_CLASS_NORMALS_ALL",SOURCE_DEFAULT_CLASS_NORMALS_ALL;
 "SOURCE_BLOCK_PASS_SELECTED_NF_EXECUTION",SOURCE_BLOCK_PASS_SELECTED_NF_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF CLASS EXECUTION VERIFIED] %s\n%!" name)source_nf_class_execution_theorems;;
