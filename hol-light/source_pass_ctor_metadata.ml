(* The successful block pass retains the recognized constructor names and
   universe parameters through former normalization and class generation. *)
open Con_leche;;
open Source_class_ctor_levels;;
open Source_split_ctor_trace;;
open Source_installed_ctor_origin;;
open Source_ctor_accepted_calls;;
let SOURCE_BLOCK_PASS_CTOR_NAMES = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_flat(source_passCtors q)=source_allCtors p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_allCtors(source_passShape q)=source_allCtors p /\
    source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS;SOURCE_ACCEPTED_CTOR_ROWS_EXACT];
    ASM_REWRITE_TAC[GSYM SOURCE_BLOCK_ALL_CTORS]]);;
let SOURCE_BLOCK_PASS_CTOR_LEVEL_PARAMS = prove
 (`!r fe p isRec q. source_blockLevelParams p /\ source_checkBlockPass r fe p isRec=INR q ==>
   ALL(ALL(\ca:constant_val#num. cv_lparams(FST ca)=source_blockLps(source_passShape q)))(source_passCtors q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_blockLevelParams(source_passShape q) /\
    source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_LEVEL_PARAMS;SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL_MAP;o_DEF] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_LEVEL_PARAMS;ALL_MEM]);;
let SOURCE_PASS_GENERATED_CTOR_LEVELS = prove
 (`!r fe p isRec q genEnv tys ms.
   source_blockLevelParams p /\ source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms ==>
   ALL source_majorCtorLevels ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_NFS_CTOR_LEVELS THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`genEnv:kenv`;`source_passShape q`;
    `tys:kexpr list`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_CTOR_LEVELS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_passShape q`;
    `source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_LEVEL_PARAMS]);;
let SOURCE_PASS_GENERATED_CTOR_LOOKUP = prove
 (`!r fe p isRec q genEnv tys ms c ca np.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   MEM ca(source_majorCtors(source_getDefault ms c source_defaultMajor)) ==>
   ?actual. Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (cv_name(FST ca))=SOME(CICtor(FST ca)actual(SND ca))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTOR_ORIGIN_INSTALLED THEN
  SUBGOAL_THEN `source_flat(source_passCtors q)=source_allCtors p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_NAMES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
     SOURCE_BLOCK_PASS_CTOR_ORIGIN_UNIQUE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `genEnv:kenv`;`tys:kexpr list`;`ms:source_target_major list`]SOURCE_BLOCK_PASS_SPLIT_CTOR_ORIGINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ms:source_target_major list`;`source_flattenEnv(source_passEnv q)`;`source_passCtors q`]
    SOURCE_DEFAULT_CLASS_CTOR_ORIGINS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:num`) THEN ASM_MESON_TAC[ALL_MEM]);;
let source_pass_ctor_metadata_theorems=[
 "SOURCE_BLOCK_PASS_CTOR_NAMES",SOURCE_BLOCK_PASS_CTOR_NAMES;
 "SOURCE_BLOCK_PASS_CTOR_LEVEL_PARAMS",SOURCE_BLOCK_PASS_CTOR_LEVEL_PARAMS;
 "SOURCE_PASS_GENERATED_CTOR_LEVELS",SOURCE_PASS_GENERATED_CTOR_LEVELS;
 "SOURCE_PASS_GENERATED_CTOR_LOOKUP",SOURCE_PASS_GENERATED_CTOR_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS CTOR METADATA VERIFIED] %s\n%!" name)source_pass_ctor_metadata_theorems;;
