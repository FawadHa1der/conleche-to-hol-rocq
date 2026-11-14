(* Actual accepted source passes establish both declared and normalized
   constructor ranges used by generated minor formation. *)
open Con_leche;;
open Source_range_pass_state;;
open Source_pass_generator_bounds;;
open Source_class_ctor_scope;;
open Source_class_normal_range;;
open Source_class_ctrs_range;;
let SOURCE_PASS_CLASS_CTOR_RANGE = prove
 (`!r fe p isRec q. source_envScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q ==>
   ALL(\m. ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m))(source_passClasses q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_DECLARATION_SCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_CTOR_RANGE THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;
    `source_flattenEnv(source_passEnv q)`;`source_passShape q`;`source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_PASS_GENERATED_CTOR_RANGES = prove
 (`!r fe p isRec q env2 ms cs.
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)(source_passClasses q)=INR ms /\
   source_classesCtors r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)ms 0 ms=INR cs ==>
   ALL(ALL(\x. source_fvarRange(source_ctorDeclared x)<=source_bs_nP(source_passShape q) /\
     source_fvarRange(source_ctorWalked x)<=source_bs_nP(source_passShape q)))cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m))ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_CTOR_RANGE THEN MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`env2:kenv`;
     `source_passShape q`;`MAP cv_type(source_passFormers q)`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_PASS_CLASS_CTOR_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP(source_passShape q))(source_majorArgs m))ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_ARGS_BOUNDS THEN MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`env2:kenv`;
      `MAP cv_type(source_passFormers q)`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_CLASS_BOUNDS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape q))(source_majorNfs m))ms` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_NORMALS_RANGE THEN MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`env2:kenv`;
      `source_passShape q`;`MAP cv_type(source_passFormers q)`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
      SOURCE_BLOCK_PASS_RANGE_TABLE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLASSES_CTORS_TYPES_RANGE THEN MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`env2:kenv`;
    `source_passShape q`;`MAP cv_type(source_passFormers q)`;`source_passReading q`;`ms:source_target_major list`;`0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`ms:source_target_major list`;`source_passShape q`]SOURCE_DEFAULT_CLASS_ARGS_BOUNDS) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_DEFAULT_CLASS_NORMALS_RANGE THEN ASM_REWRITE_TAC[]]);;
let source_pass_ctor_ranges_theorems=[
 "SOURCE_PASS_CLASS_CTOR_RANGE",SOURCE_PASS_CLASS_CTOR_RANGE;
 "SOURCE_PASS_GENERATED_CTOR_RANGES",SOURCE_PASS_GENERATED_CTOR_RANGES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PASS CTOR RANGES VERIFIED] %s\n%!" name)source_pass_ctor_ranges_theorems;;
