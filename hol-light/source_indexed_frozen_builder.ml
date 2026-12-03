(* The actual insert-if-new frozen-base builder. Every inserted counter
   points back to its predicted name. Counter injectivity is derived
   even for missing chunks, repeated counters and arbitrary shard routing. *)
open Con_leche;;
open Source_indexed_frozen_slots;;
open Source_indexed_frozen_commit;;
open Source_indexed_worker_twins;;
let SOURCE_FROZEN_SLOTS_OF = new_definition
 `source_frozenSlotsOf (pred:(kname#num#num)list) m <=>
   !name c k j.m name=SOME(c,k,j) ==> c<LENGTH pred /\ FST(EL c pred)=name`;;
let SOURCE_FROZEN_SHARD_ONE = new_definition
 `source_frozenShardOne pred off i m=
   if off+i<LENGTH pred then
    let entry=EL(off+i)pred in
    if m(FST entry)=NONE then
      (\name.if name=FST entry then SOME(off+i,SND entry) else m name)
    else m
   else m`;;
let SOURCE_FROZEN_SHARD_INSERT = new_recursive_definition list_RECURSION
 `(!pred off m.source_frozenShardInsert [] pred off m=m) /\
  (!i rest pred off m.source_frozenShardInsert(CONS i rest)pred off m=
   source_frozenShardInsert rest pred off(source_frozenShardOne pred off i m))`;;
let SOURCE_FROZEN_SLOTS_OF_EMPTY = prove
 (`!pred.source_frozenSlotsOf pred(\name.NONE)`,
  REWRITE_TAC[SOURCE_FROZEN_SLOTS_OF;distinctness "option"]);;
let SOURCE_FROZEN_SHARD_ONE_SLOTS = prove
 (`!pred off i m.source_frozenSlotsOf pred m ==>
   source_frozenSlotsOf pred(source_frozenShardOne pred off i m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FROZEN_SHARD_ONE;LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_FROZEN_SLOTS_OF] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN ASM_MESON_TAC[]);;
let SOURCE_FROZEN_SHARD_INSERT_SLOTS = prove
 (`!cs pred off m.source_frozenSlotsOf pred m ==>
   source_frozenSlotsOf pred(source_frozenShardInsert cs pred off m)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FROZEN_SHARD_INSERT] THEN
  ASM_MESON_TAC[SOURCE_FROZEN_SHARD_ONE_SLOTS]);;
let SOURCE_FROZEN_BUILD_CHUNKS = new_recursive_definition list_RECURSION
 `(!pred offs buckets s m.source_frozenBuildChunks [] pred offs buckets s m=m) /\
  (!t rest pred offs buckets s m.source_frozenBuildChunks(CONS t rest)pred offs buckets s m=
   source_frozenBuildChunks rest pred offs buckets s
    (source_frozenShardInsert
      (if t<LENGTH buckets /\ s<LENGTH(EL t buckets) then EL s(EL t buckets) else [])pred
      (if t<LENGTH offs then EL t offs else 0)m))`;;
let SOURCE_FROZEN_BUILD_CHUNKS_SLOTS = prove
 (`!chunks pred offs buckets s m.source_frozenSlotsOf pred m ==>
   source_frozenSlotsOf pred(source_frozenBuildChunks chunks pred offs buckets s m)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FROZEN_BUILD_CHUNKS] THEN
  ASM_MESON_TAC[SOURCE_FROZEN_SHARD_INSERT_SLOTS]);;
let SOURCE_FROZEN_BUILD_SHARD = new_definition
 `source_frozenBuildShard pred offs buckets s=
   source_frozenBuildChunks(list_of_seq I(LENGTH buckets))pred offs buckets s(\name.NONE)`;;
let SOURCE_FROZEN_BUILD_SHARD_SLOTS = prove
 (`!pred offs buckets s.source_frozenSlotsOf pred(source_frozenBuildShard pred offs buckets s)`,
  REWRITE_TAC[SOURCE_FROZEN_BUILD_SHARD] THEN
  MESON_TAC[SOURCE_FROZEN_BUILD_CHUNKS_SLOTS;SOURCE_FROZEN_SLOTS_OF_EMPTY]);;
let SOURCE_FROZEN_BASE_GET = new_definition
 `source_frozenBaseGet pick shards name=
   if pick name<LENGTH shards then EL(pick name)shards name else NONE`;;
let SOURCE_FROZEN_BASE_GET_SLOTS = prove
 (`!pred pick shards.ALL(source_frozenSlotsOf pred)shards ==>
   source_frozenSlotsOf pred(source_frozenBaseGet pick shards)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_EL;SOURCE_FROZEN_SLOTS_OF;SOURCE_FROZEN_BASE_GET] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_FROZEN_SLOTS_OF_INJ = prove
 (`!pred B.source_frozenSlotsOf pred B ==> source_frozenBaseInj B`,
  REWRITE_TAC[SOURCE_FROZEN_SLOTS_OF;SOURCE_FROZEN_BASE_INJ] THEN MESON_TAC[]);;
let SOURCE_FROZEN_BUILT_BASE_INJ = prove
 (`!pred offs buckets shardIds pick.
   source_frozenBaseInj(source_frozenBaseGet pick(MAP(source_frozenBuildShard pred offs buckets)shardIds))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_FROZEN_SLOTS_OF_INJ THEN
  EXISTS_TAC `pred:(kname#num#num)list` THEN MATCH_MP_TAC SOURCE_FROZEN_BASE_GET_SLOTS THEN
  REWRITE_TAC[ALL_MAP;ALL_MEM] THEN MESON_TAC[SOURCE_FROZEN_BUILD_SHARD_SLOTS]);;
let SOURCE_INDEXED_BUILT_FROZEN_COMMIT = prove
 (`!pred offs buckets shardIds pick slots fe cs Q.
   let B=source_frozenBaseGet pick(MAP(source_frozenBuildShard pred offs buckets)shardIds) in
   source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\
   source_frozenCommitOK B slots(source_indexedVisible fe)cs Q ==>
   source_indexedBelow(source_indexedPushTables Q(source_indexedPushAll cs fe)) /\
   source_indexedViewAgrees B slots(source_indexedPushTables Q(source_indexedPushAll cs fe)) /\
   source_indexedTwin
    (source_indexedWorkerView B slots
      (source_indexedVisible(source_indexedPushTables Q(source_indexedPushAll cs fe))))
    (source_indexedPushTables Q(source_indexedPushAll cs fe))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MESON_TAC[SOURCE_FROZEN_BUILT_BASE_INJ;SOURCE_INDEXED_FROZEN_COMMIT;SOURCE_INDEXED_WORKER_TWIN]);;
let source_indexed_frozen_builder_theorems=[
 "SOURCE_FROZEN_SLOTS_OF_EMPTY",SOURCE_FROZEN_SLOTS_OF_EMPTY;
 "SOURCE_FROZEN_SHARD_ONE_SLOTS",SOURCE_FROZEN_SHARD_ONE_SLOTS;
 "SOURCE_FROZEN_SHARD_INSERT_SLOTS",SOURCE_FROZEN_SHARD_INSERT_SLOTS;
 "SOURCE_FROZEN_BUILD_CHUNKS_SLOTS",SOURCE_FROZEN_BUILD_CHUNKS_SLOTS;
 "SOURCE_FROZEN_BUILD_SHARD_SLOTS",SOURCE_FROZEN_BUILD_SHARD_SLOTS;
 "SOURCE_FROZEN_BASE_GET_SLOTS",SOURCE_FROZEN_BASE_GET_SLOTS;
 "SOURCE_FROZEN_SLOTS_OF_INJ",SOURCE_FROZEN_SLOTS_OF_INJ;
 "SOURCE_FROZEN_BUILT_BASE_INJ",SOURCE_FROZEN_BUILT_BASE_INJ;
 "SOURCE_INDEXED_BUILT_FROZEN_COMMIT",SOURCE_INDEXED_BUILT_FROZEN_COMMIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED FROZEN BUILDER VERIFIED] %s\n%!" name)source_indexed_frozen_builder_theorems;;
