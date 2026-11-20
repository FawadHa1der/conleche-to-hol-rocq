(* Every selected normalized record retains the actual successful class
   comparison with its restored level and parameter arguments. *)
open Con_leche;;
open Source_nf_class_execution;;
let SOURCE_TARGET_MAJOR_NFS_MATCH = prove
 (`!tbl r env p tys pfvs us ds ctors out.
   source_targetMajorNfs r env p tys pfvs us ds(ctors:(constant_val#num)list)tbl=INR out ==>
   ALL(\e. source_targetClassMatch r env p tys pfvs us ds(source_nfLevels e)(source_nfArgs e)=INR T)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THENL
   [MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_ctor_nf list` then SUBST_ALL_TAC(SYM th) else failwith "normal output") THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL]) THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_NF_MATCHES = new_definition
 `source_classNfMatches r env p tys m <=>
  ALL(\e. source_targetClassMatch r env p tys(source_majorOpeners m)(source_majorLevels m)(source_majorArgs m)
    (source_nfLevels e)(source_nfArgs e)=INR T)(source_majorNfs m)`;;
let SOURCE_CLASSES_NFS_MATCHES = prove
 (`!ms r env p tys tbl out. source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(source_classNfMatches r env p tys)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_NF_MATCHES;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN
    MATCH_MP_TAC SOURCE_TARGET_MAJOR_NFS_MATCH THEN
    MAP_EVERY EXISTS_TAC[`tbl:source_nest_ctor_nf list`;`source_majorCtors h`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `tbl:source_nest_ctor_nf list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_DEFAULT_CLASS_NF_MATCHES = prove
 (`!ms r env p tys. ALL(source_classNfMatches r env p tys)ms ==>
   !c. source_classNfMatches r env p tys(source_getDefault ms c source_defaultMajor)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_CLASS_NF_MATCHES;SOURCE_DEFAULT_MAJOR;SOURCE_MAJORNFS;ALL]]);;
let SOURCE_SELECTED_NF_CLASS_MATCH = prove
 (`!initial r env p tys tbl ms c entry.
   source_classesNfs r env p tys tbl initial=INR ms /\
   MEM entry(source_majorNfs(source_getDefault ms c source_defaultMajor)) ==>
   source_targetClassMatch r env p tys(source_majorOpeners(source_getDefault ms c source_defaultMajor))
    (source_majorLevels(source_getDefault ms c source_defaultMajor))(source_majorArgs(source_getDefault ms c source_defaultMajor))
    (source_nfLevels entry)(source_nfArgs entry)=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_classNfMatches r env p tys)ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_MATCHES THEN MAP_EVERY EXISTS_TAC[`initial:source_target_major list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ms:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`]
    SOURCE_DEFAULT_CLASS_NF_MATCHES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:num`) THEN REWRITE_TAC[SOURCE_CLASS_NF_MATCHES;GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `entry:source_nest_ctor_nf`) THEN ASM_REWRITE_TAC[]);;
let source_nf_match_trace_theorems=[
 "SOURCE_TARGET_MAJOR_NFS_MATCH",SOURCE_TARGET_MAJOR_NFS_MATCH;
 "SOURCE_CLASSES_NFS_MATCHES",SOURCE_CLASSES_NFS_MATCHES;
 "SOURCE_DEFAULT_CLASS_NF_MATCHES",SOURCE_DEFAULT_CLASS_NF_MATCHES;
 "SOURCE_SELECTED_NF_CLASS_MATCH",SOURCE_SELECTED_NF_CLASS_MATCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF MATCH TRACE VERIFIED] %s\n%!" name)source_nf_match_trace_theorems;;
