(* Actual corrected block PASS relation. The generated class reading,
   positivity/seed metadata and complete memo effects agree. Only each
   result's stored environment differs, by the same literal pushes. *)
open Con_leche;;
open Source_actual_cached_indexed_blocks;;
open Source_actual_cached_indexed_classes;;
open Source_actual_cached_prefix_congruence;;
open Source_actual_cached_positivity_congruence;;
open Source_cached_relational_push;;
open Source_cached_core_congruence;;
open Source_cached_calls;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_block_pass_records;;
open Source_table_records;;
let SOURCE_PASS_ERASE_ENV = new_definition
 `source_passEraseEnv q=SourceBlockPass source_fullEmpty(source_passFormers q)(source_passShape q)(source_passCtors q)(source_passSorts q)(source_passKinds q)(source_passNormals q)(source_passParams q)(source_passReading q)(source_passClasses q)(source_passTable q)`;;
let SOURCE_CACHED_PASS_REL = new_definition
 `source_cachedPassRel left right(a:source_indexed_env#source_block_pass)(b:source_indexed_env#source_block_pass) <=>
   source_indexedPushedFrom left right(FST a)(FST b) /\
   source_passEnv(SND a)=source_indexedEnv(FST a) /\
   source_passEnv(SND b)=source_indexedEnv(FST b) /\
   source_passEraseEnv(SND a)=source_passEraseEnv(SND b)`;;
let SOURCE_PASS_ERASE_ENV_FIELDS = prove
 (`!a b.source_passEraseEnv a=source_passEraseEnv b <=>
   source_passFormers a=source_passFormers b /\
   source_passShape a=source_passShape b /\
   source_passCtors a=source_passCtors b /\
   source_passSorts a=source_passSorts b /\
   source_passKinds a=source_passKinds b /\
   source_passNormals a=source_passNormals b /\
   source_passParams a=source_passParams b /\
   source_passReading a=source_passReading b /\
   source_passClasses a=source_passClasses b /\
   source_passTable a=source_passTable b`,
  REWRITE_TAC[SOURCE_PASS_ERASE_ENV;injectivity "source_block_pass"]);;
let SOURCE_ACTUAL_CACHED_INDEXED_PASS_TWINS = prove
 (`!fuel mode exclusive key left right p isRec.source_indexedTwin left right ==>
   source_cachedRelRun(source_cachedPassRel left right)
    (source_actualCachedIndexedBlockPass fuel mode exclusive key left p isRec)
    (source_actualCachedIndexedBlockPass fuel mode exclusive key right p isRec)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_PASS] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND THEN
  EXISTS_TAC `source_indexedPushedPayload left right:
   (source_indexed_env#constant_val list#source_block_shape#((constant_val#num)list)list#((klevel list)list)list)->
   (source_indexed_env#constant_val list#source_block_shape#((constant_val#num)list)list#((klevel list)list)list)->bool` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_TWINS];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`a:source_indexed_env#constant_val list#source_block_shape#((constant_val#num)list)list#((klevel list)list)list`;
    `b:source_indexed_env#constant_val list#source_block_shape#((constant_val#num)list)list#((klevel list)list)list`] THEN
  REWRITE_TAC[SOURCE_INDEXED_PUSHED_PAYLOAD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `source_cachedReadEq
    (FST(a:source_indexed_env#constant_val list#source_block_shape#((constant_val#num)list)list#((klevel list)list)list))
    (FST b) /\ source_indexedFind(FST a)=source_indexedFind(FST b)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TWINS;
      SOURCE_CACHED_READ_EQ;SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE];ALL_TAC] THEN
  ASM_SIMP_TAC[LET_DEF;LET_END_DEF;SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_SEEDS_CONGRUENCE] THEN
  REPEAT(MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC) THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_PURE THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PASS_REL;SOURCE_PASS_ERASE_ENV;FST;SND;
    SOURCE_PASS_ENV;SOURCE_PASS_FORMERS;SOURCE_PASS_SHAPE;SOURCE_PASS_CTORS;
    SOURCE_PASS_SORTS;SOURCE_PASS_KINDS;SOURCE_PASS_NORMALS;SOURCE_PASS_PARAMS;
    SOURCE_PASS_READING;SOURCE_PASS_CLASSES;SOURCE_PASS_TABLE]);;
let source_actual_cached_pass_twins_theorems=[
 "SOURCE_PASS_ERASE_ENV_FIELDS",SOURCE_PASS_ERASE_ENV_FIELDS;
 "SOURCE_ACTUAL_CACHED_INDEXED_PASS_TWINS",SOURCE_ACTUAL_CACHED_INDEXED_PASS_TWINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED PASS TWINS VERIFIED] %s\n%!" name)source_actual_cached_pass_twins_theorems;;
