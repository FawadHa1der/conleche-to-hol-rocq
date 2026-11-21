(* Every accepted class carries the same actual common parameter opener
   vector. This supplies K53's opener bound without a caller-side oracle. *)
open Con_leche;;
open Source_major_arity_run;;
let SOURCE_TARGET_MAJOR_OPENERS = prove
 (`!env p ctors pfvs fvs ty m. source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   source_majorOpeners m=pfvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   (MP_TAC(ISPEC t(cases "option")) THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `pos:num` ASSUME_TAC)))g) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJOROPENERS]);;
let SOURCE_CLASS_MAJORS_OPENERS = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(\m. source_majorOpeners m=pfvs)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_OPENERS]);;
let SOURCE_CLASSES_NFS_OPENERS = prove
 (`!ms pfvs r env p tys tbl out.
   ALL(\m. source_majorOpeners m=pfvs)ms /\ source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. source_majorOpeners m=pfvs)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_PASS_CLASSES_OPENERS = prove
 (`!r fe p isRec q genEnv tys ms.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms ==>
   ALL(\m. source_majorOpeners m=source_passParams q)ms /\
   !c. LENGTH(source_majorOpeners(source_getDefault ms c source_defaultMajor))<=source_bs_nP(source_passShape q)+source_blockK(source_passShape q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. source_majorOpeners m=source_passParams q)ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_OPENERS THEN
    MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`genEnv:kenv`;`source_passShape q`;
      `tys:kexpr list`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
      SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_checkBlockClasses r(source_flattenEnv(source_passEnv q))(source_passShape q)
      (source_passParams q)(source_passCtors q)=INR(source_passReading q,source_passClasses q)` MP_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SOURCE_CLASS_MAJORS_OPENERS THEN
      MAP_EVERY EXISTS_TAC[`keys:source_class_key list`;`r:source_calls`;
       `source_flattenEnv(source_passEnv q)`;`source_passShape q`;`source_passCtors q`] THEN
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `source_majorOpeners(EL c(ms:source_target_major list))=source_passParams q` SUBST1_TAC THENL
     [ASM_MESON_TAC[ALL_EL];
      SUBGOAL_THEN `LENGTH(source_passParams q)=source_bs_nP(source_passShape q)` SUBST1_TAC THENL
       [ASM_MESON_TAC[SOURCE_BLOCK_PASS_PARAMETER_LENGTH];REWRITE_TAC[LE_ADD]]];
    REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJOROPENERS;LENGTH;LE_0]]);;
let source_pass_major_openers_theorems=[
 "SOURCE_TARGET_MAJOR_OPENERS",SOURCE_TARGET_MAJOR_OPENERS;
 "SOURCE_CLASS_MAJORS_OPENERS",SOURCE_CLASS_MAJORS_OPENERS;
 "SOURCE_CLASSES_NFS_OPENERS",SOURCE_CLASSES_NFS_OPENERS;
 "SOURCE_PASS_CLASSES_OPENERS",SOURCE_PASS_CLASSES_OPENERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS MAJOR OPENERS VERIFIED] %s\n%!" name)source_pass_major_openers_theorems;;
