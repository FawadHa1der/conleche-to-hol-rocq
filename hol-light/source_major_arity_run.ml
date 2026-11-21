(* Retain the actual arity-producing executions across class construction.
   Outside counts come from the container lookup and instantiated raw
   former; own counts come from the common parameter prefix. *)
open Con_leche;;
open Source_major_ctor_source;;
open Source_checked_prefix_context;;
open Source_generator_outside_metadata;;
let SOURCE_MAJOR_ARITY_RUN = new_definition
 `source_majorArityRun env p major <=>
   LENGTH(source_majorArgs major)=source_majorNumParams major /\
   (match source_majorMember major with
    NONE -> source_targetCtorsOf env(source_majorInd major)=SOME(source_majorNumParams major,source_majorCtors major) /\
      ?s. source_targetOutsideInst env(source_majorInd major)(source_majorLevels major)(source_majorArgs major)=
       INR(source_majorNumIndices major,s)
    | SOME t -> source_majorNumParams major=source_bs_nP p /\ source_majorLevels major=MAP LParam(source_blockLps p))`;;
let SOURCE_TARGET_MAJOR_ARITY_RUN = prove
 (`!env p ctors pfvs fvs ty major.
   source_bs_nP p<=LENGTH fvs /\ source_targetMajorOf env p ctors pfvs fvs ty=INR major ==>
   source_majorArityRun env p major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR major` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`major:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN;SOURCE_MAJORARGS;SOURCE_MAJORNUMPARAMS;SOURCE_MAJORMEMBER;
    SOURCE_MAJORIND;SOURCE_MAJORCTORS;SOURCE_MAJORLEVELS;SOURCE_MAJORNUMINDICES] THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_CLASS_MAJORS_ARITY_RUN = prove
 (`!keys r env p ctors pfvs ms. source_bs_nP p<=LENGTH pfvs /\
   source_classMajors r env p ctors pfvs keys=INR ms ==> ALL(source_majorArityRun env p)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_ARITY_RUN]);;
let SOURCE_BLOCK_CLASSES_ARITY_RUN = prove
 (`!r env p params ctors rd ms. source_bs_nP p<=LENGTH params /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==> ALL(source_majorArityRun env p)ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_ARITY_RUN]);;
let SOURCE_MAJOR_WITH_NFS_ARITY_RUN = prove
 (`!env p major es. source_majorArityRun env p(source_majorWithNfs major es) <=> source_majorArityRun env p major`,
  REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_ARITY_RUN = prove
 (`!ms r genEnv p tys tbl out env.
   ALL(source_majorArityRun env p)ms /\ source_classesNfs r genEnv p tys tbl ms=INR out ==>
   ALL(source_majorArityRun env p)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_ARITY_RUN] THEN ASM_MESON_TAC[]);;
let SOURCE_PASS_CLASSES_ARITY_RUN = prove
 (`!r fe p isRec q genEnv tys ms.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms ==>
   ALL(source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_NFS_ARITY_RUN THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`genEnv:kenv`;`tys:kexpr list`;`source_passTable q`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARITY_RUN THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_PASS_PARAMETER_LENGTH;LE_REFL]);;
let source_major_arity_run_theorems=[
 "SOURCE_TARGET_MAJOR_ARITY_RUN",SOURCE_TARGET_MAJOR_ARITY_RUN;
 "SOURCE_CLASS_MAJORS_ARITY_RUN",SOURCE_CLASS_MAJORS_ARITY_RUN;
 "SOURCE_BLOCK_CLASSES_ARITY_RUN",SOURCE_BLOCK_CLASSES_ARITY_RUN;
 "SOURCE_MAJOR_WITH_NFS_ARITY_RUN",SOURCE_MAJOR_WITH_NFS_ARITY_RUN;
 "SOURCE_CLASSES_NFS_ARITY_RUN",SOURCE_CLASSES_NFS_ARITY_RUN;
 "SOURCE_PASS_CLASSES_ARITY_RUN",SOURCE_PASS_CLASSES_ARITY_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR ARITY RUN VERIFIED] %s\n%!" name)source_major_arity_run_theorems;;
