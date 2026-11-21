(* A cache witness carries the frame and all descendant constructor-table
   entries, so later generated rule selection can recover that same frame. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_cache;;
open Source_positivity_recorded_frames;;
open Source_constructor_key_support;;
let SOURCE_POS_KEY_RECORD = new_definition
 `source_posKeyRecord r env ctx tbl key <=> ?grp ts.
   source_posDeriv r env ctx(SourcePosFrame[](source_keyLevels key)(source_keyArgs key)grp)ts /\
   MEM(source_keyName key)(MAP FST grp) /\
   source_posFrameRecords r env ctx tbl[](source_keyLevels key)(source_keyArgs key)grp /\
   source_posTreeRecords r env ctx tbl ts`;;
let SOURCE_POS_RECORDED_CACHE = new_definition
 `source_posRecordedCache r env ctx st <=>
   ALL(source_posKeyRecord r env ctx(source_stateCtorNfs st))(source_stateKeys st)`;;
let SOURCE_POS_KEY_RECORD_MONO = prove
 (`!r env ctx tbl tbl' key.
   (!nf. MEM nf tbl ==> MEM nf tbl') /\ source_posKeyRecord r env ctx tbl key ==>
   source_posKeyRecord r env ctx tbl' key`,
  REWRITE_TAC[SOURCE_POS_KEY_RECORD] THEN MESON_TAC[SOURCE_POS_FRAME_RECORDS_MONO;SOURCE_POS_TREE_RECORDS_MONO]);;
let SOURCE_POS_RECORDED_CACHE_GROW = prove
 (`!r env ctx st out.
   source_posRecordedCache r env ctx st /\ source_stateKeys out=source_stateKeys st /\
   (!nf. MEM nf(source_stateCtorNfs st) ==> MEM nf(source_stateCtorNfs out)) ==>
   source_posRecordedCache r env ctx out`,
  REWRITE_TAC[SOURCE_POS_RECORDED_CACHE;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_POS_KEY_RECORD_MONO]);;
let SOURCE_POS_RECORDED_CACHE_EMPTY = prove
 (`!r env ctx. source_posRecordedCache r env ctx source_emptyNestState`,
  REWRITE_TAC[SOURCE_POS_RECORDED_CACHE;SOURCE_NEST_EMPTY_STATE;SOURCE_STATEKEYS;ALL]);;
let SOURCE_POS_RECORDED_CACHE_FORGET = prove
 (`!r env ctx st. source_posRecordedCache r env ctx st ==> source_keysAll(source_posCachedFrame r env ctx)st`,
  REWRITE_TAC[SOURCE_POS_RECORDED_CACHE;SOURCE_KEYS_ALL;GSYM ALL_MEM;SOURCE_POS_KEY_RECORD;SOURCE_POS_CACHED_FRAME] THEN MESON_TAC[]);;
let source_positivity_recorded_cache_theorems=[
 "SOURCE_POS_KEY_RECORD_MONO",SOURCE_POS_KEY_RECORD_MONO;
 "SOURCE_POS_RECORDED_CACHE_GROW",SOURCE_POS_RECORDED_CACHE_GROW;
 "SOURCE_POS_RECORDED_CACHE_EMPTY",SOURCE_POS_RECORDED_CACHE_EMPTY;
 "SOURCE_POS_RECORDED_CACHE_FORGET",SOURCE_POS_RECORDED_CACHE_FORGET];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RECORDED CACHE VERIFIED] %s\n%!" name)source_positivity_recorded_cache_theorems;;
