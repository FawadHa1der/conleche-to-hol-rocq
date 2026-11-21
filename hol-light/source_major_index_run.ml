(* The current-member index count is retained from the exact shape selected
   by targetMajorOf, independently of any chosen stored record. *)
open Con_leche;;
open Source_major_arity_run;;
let SOURCE_MAJOR_INDEX_RUN = new_definition
 `source_majorIndexRun p major <=> !t. source_majorMember major=SOME t ==>
   source_majorNumIndices major=source_ms_nIdx(source_blockMemberAt p t)`;;
let SOURCE_TARGET_MAJOR_INDEX_RUN = prove
 (`!env p ctors pfvs fvs ty major. source_targetMajorOf env p ctors pfvs fvs ty=INR major ==>
   source_majorIndexRun p major`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR major` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`major:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJOR_INDEX_RUN;SOURCE_MAJORMEMBER;SOURCE_MAJORNUMINDICES;
    distinctness "option";injectivity "option"] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_AT;SOURCE_NTH_OPTION_RUN]);;
let SOURCE_CLASS_MAJORS_INDEX_RUN = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(source_majorIndexRun p)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_INDEX_RUN]);;
let SOURCE_MAJOR_WITH_NFS_INDEX_RUN = prove
 (`!p major es. source_majorIndexRun p(source_majorWithNfs major es) <=> source_majorIndexRun p major`,
  REWRITE_TAC[SOURCE_MAJOR_INDEX_RUN;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_INDEX_RUN = prove
 (`!ms r env p tys tbl out.
   ALL(source_majorIndexRun p)ms /\ source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(source_majorIndexRun p)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_INDEX_RUN] THEN ASM_MESON_TAC[]);;
let SOURCE_PASS_CLASSES_INDEX_RUN = prove
 (`!r fe p isRec q env tys ms.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms ==>
   ALL(source_majorIndexRun(source_passShape q))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLASSES_NFS_INDEX_RUN THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`env:kenv`;`tys:kexpr list`;`source_passTable q`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `source_checkBlockClasses r(source_flattenEnv(source_passEnv q))(source_passShape q)
    (source_ctxParams ctx)(source_passCtors q)=INR(source_passReading q,source_passClasses q)`) THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_INDEX_RUN]);;
let source_major_index_run_theorems=[
 "SOURCE_TARGET_MAJOR_INDEX_RUN",SOURCE_TARGET_MAJOR_INDEX_RUN;
 "SOURCE_CLASS_MAJORS_INDEX_RUN",SOURCE_CLASS_MAJORS_INDEX_RUN;
 "SOURCE_MAJOR_WITH_NFS_INDEX_RUN",SOURCE_MAJOR_WITH_NFS_INDEX_RUN;
 "SOURCE_CLASSES_NFS_INDEX_RUN",SOURCE_CLASSES_NFS_INDEX_RUN;
 "SOURCE_PASS_CLASSES_INDEX_RUN",SOURCE_PASS_CLASSES_INDEX_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR INDEX RUN VERIFIED] %s\n%!" name)source_major_index_run_theorems;;
