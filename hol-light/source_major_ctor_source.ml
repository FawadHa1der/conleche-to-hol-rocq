(* Actual class construction records either an exact prior container
   lookup or a particular current-block constructor row. *)
open Con_leche;;
open Source_class_input_closure;;
open Source_projected_member_metadata;;
let SOURCE_MAJOR_CTOR_SOURCE = new_definition
 `source_majorCtorSource env p ctors m <=> match source_majorMember m with
   NONE -> source_findIndex(source_majorInd m)(source_memberNames p)=NONE /\
    ?np. source_targetCtorsOf env(source_majorInd m)=SOME(np,source_majorCtors m)
   | SOME t -> source_nthOption(source_memberNames p)t=SOME(source_majorInd m) /\
       source_nthOption ctors t=SOME(source_majorCtors m)`;;
let SOURCE_TARGET_MAJOR_CTOR_SOURCE = prove
 (`!env p ctors pfvs fvs ty m. source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   source_majorCtorSource env p ctors m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   (MP_TAC(ISPEC t(cases "option")) THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `pos:num` ASSUME_TAC)))g) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE;SOURCE_MAJORCTORS;SOURCE_MAJORMEMBER;SOURCE_MAJORIND] THEN
  ASM_MESON_TAC[PAIR;SOURCE_FIND_INDEX_NTH]);;
let SOURCE_CLASS_MAJORS_CTOR_SOURCE = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(source_majorCtorSource env p ctors)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_CTOR_SOURCE]);;
let SOURCE_BLOCK_CLASSES_CTOR_SOURCE = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(source_majorCtorSource env p ctors)ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_CTOR_SOURCE]);;
let SOURCE_MAJOR_WITH_NFS_CTOR_SOURCE = prove
 (`!env p ctors m es. source_majorCtorSource env p ctors(source_majorWithNfs m es) <=>
   source_majorCtorSource env p ctors m`,
  REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_CTOR_SOURCE = prove
 (`!ms r genEnv p tys tbl out env ctors.
   ALL(source_majorCtorSource env p ctors)ms /\ source_classesNfs r genEnv p tys tbl ms=INR out ==>
   ALL(source_majorCtorSource env p ctors)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_CTOR_SOURCE] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_PASS_CTOR_SOURCE = prove
 (`!r fe p isRec q genEnv tys ms. source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms ==>
   ALL(source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_NFS_CTOR_SOURCE THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`genEnv:kenv`;
    `tys:kexpr list`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_CTOR_SOURCE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_ctxParams ctx`;`source_passReading q`] THEN ASM_REWRITE_TAC[]);;
let source_major_ctor_source_theorems=[
 "SOURCE_TARGET_MAJOR_CTOR_SOURCE",SOURCE_TARGET_MAJOR_CTOR_SOURCE;
 "SOURCE_CLASS_MAJORS_CTOR_SOURCE",SOURCE_CLASS_MAJORS_CTOR_SOURCE;
 "SOURCE_BLOCK_CLASSES_CTOR_SOURCE",SOURCE_BLOCK_CLASSES_CTOR_SOURCE;
 "SOURCE_MAJOR_WITH_NFS_CTOR_SOURCE",SOURCE_MAJOR_WITH_NFS_CTOR_SOURCE;
 "SOURCE_CLASSES_NFS_CTOR_SOURCE",SOURCE_CLASSES_NFS_CTOR_SOURCE;
 "SOURCE_BLOCK_PASS_CTOR_SOURCE",SOURCE_BLOCK_PASS_CTOR_SOURCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR CTOR SOURCE VERIFIED] %s\n%!" name)source_major_ctor_source_theorems;;
