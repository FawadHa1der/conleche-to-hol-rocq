(* Cached keys retain a concrete root-frame forest from an executed check. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_nest_key_invariant;;
open Source_constructor_key_support;;
let SOURCE_POS_CACHED_FRAME = new_definition
 `source_posCachedFrame r env ctx key <=> ?grp ts.
   MEM(source_keyName key)(MAP FST grp) /\
   source_posDeriv r env ctx(SourcePosFrame[](source_keyLevels key)(source_keyArgs key)grp)ts`;;
let SOURCE_POS_CACHED_GROUP = prove
 (`!r env ctx us ds grp ts.
   source_posDeriv r env ctx(SourcePosFrame[]us ds grp)ts ==>
   ALL(\p:kname#kexpr. source_posCachedFrame r env ctx(SourceNestKey(FST p)us ds))grp`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_CACHED_FRAME;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN
  MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `p:kname#kexpr` THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_CACHE_ACCEPT = prove
 (`!r env ctx us ds grp ts st active records.
   source_keysAll(source_posCachedFrame r env ctx)st /\
   source_posDeriv r env ctx(SourcePosFrame[]us ds grp)ts ==>
   source_keysAll(source_posCachedFrame r env ctx)
    (SourceNestState(source_nestAcceptGroup us ds grp(source_stateKeys st))active records)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_KEYS_ALL;SOURCE_STATEKEYS] THEN
  MATCH_MP_TAC SOURCE_KEYS_ACCEPT_GROUP THEN
  ASM_MESON_TAC[SOURCE_KEYS_ALL;SOURCE_POS_CACHED_GROUP]);;
let SOURCE_POS_CACHE_REUSE = prove
 (`!r env ctx n us ds st.
   source_keysAll(source_posCachedFrame r env ctx)st /\
   EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys st) ==>
   ?grp ts. MEM n(MAP FST grp) /\ source_posDeriv r env ctx(SourcePosFrame[]us ds grp)ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posCachedFrame r env ctx(SourceNestKey n us ds)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_KEYS_ALL_REUSE THEN EXISTS_TAC `st:source_nest_state` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_POS_CACHED_FRAME;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS]]);;
let source_positivity_cache_theorems=[
 "SOURCE_POS_CACHED_GROUP",SOURCE_POS_CACHED_GROUP;
 "SOURCE_POS_CACHE_ACCEPT",SOURCE_POS_CACHE_ACCEPT;
 "SOURCE_POS_CACHE_REUSE",SOURCE_POS_CACHE_REUSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CACHE VERIFIED] %s\n%!" name)source_positivity_cache_theorems;;
