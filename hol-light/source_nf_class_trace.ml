(* The selected generated class entry retains the caller and constructor
   membership from the actual accepted root or grown mutual group. *)
open Con_leche;;
open Source_nf_pass_trace;;
open Source_nf_class_execution;;
let SOURCE_BLOCK_PASS_SELECTED_NF_TRACE = prove
 (`!r fe p isRec q tys ms c name entry.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r(source_flattenEnv(source_passEnv q))(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   MEM entry(FILTER(\e. source_nfCtor e=name)(source_majorNfs(source_getDefault ms c source_defaultMajor))) ==>
   ?ctx holes.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    source_nfTraced r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)holes entry`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_TRACED_TABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`source_passClasses q`;`source_nfTraced r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)holes`;
    `r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_passShape q`;`tys:kexpr list`;
    `source_passTable q`;`ms:source_target_major list`]SOURCE_CLASSES_NFS_NORMALS_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_nfTraced r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)holes)
    (source_majorNfs(source_getDefault ms c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ms:source_target_major list`;`source_nfTraced r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)holes`]
      SOURCE_DEFAULT_CLASS_NORMALS_ALL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:num`) THEN REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MEM_FILTER;ALL_MEM]);;
let source_nf_class_trace_theorems=["SOURCE_BLOCK_PASS_SELECTED_NF_TRACE",SOURCE_BLOCK_PASS_SELECTED_NF_TRACE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF CLASS TRACE VERIFIED] %s\n%!" name)source_nf_class_trace_theorems;;
