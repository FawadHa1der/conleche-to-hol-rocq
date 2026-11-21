(* The concrete accepted-key operations retain the same frame's recorded
   constructors and descendants, including on a later root-cache hit. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_instantiated_cache;;
open Source_positivity_recorded_frames;;
open Source_nest_key_invariant;;
let SOURCE_POS_INST_CACHE_REKEY = prove
 (`!r env ctx st active records.
   source_posInstRecordedCache r env ctx st /\ records=source_stateCtorNfs st ==>
   source_posInstRecordedCache r env ctx(SourceNestState(source_stateKeys st)active records)`,
  REWRITE_TAC[SOURCE_POS_INST_CACHE;SOURCE_STATEKEYS;SOURCE_STATECTORNFS] THEN MESON_TAC[]);;
let SOURCE_POS_INST_KEY_RECORD_GROUP = prove
 (`!r env ctx tbl us ds grp ts.
   source_posInstDeriv r env ctx(SourcePosFrame[]us ds grp)ts /\
   source_posFrameRecords r env ctx tbl[]us ds grp /\ source_posTreeRecords r env ctx tbl ts ==>
   ALL(\p:kname#kexpr. source_posInstKeyRecord r env ctx tbl(SourceNestKey(FST p)us ds))grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_INST_KEY_RECORD;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN
  MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `p:kname#kexpr` THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_INST_CACHE_ACCEPT = prove
 (`!r env ctx us ds grp ts st active.
   source_posInstRecordedCache r env ctx st /\ source_posInstDeriv r env ctx(SourcePosFrame[]us ds grp)ts /\
   source_posFrameRecords r env ctx(source_stateCtorNfs st)[]us ds grp /\
   source_posTreeRecords r env ctx(source_stateCtorNfs st)ts ==>
   source_posInstRecordedCache r env ctx
    (SourceNestState(source_nestAcceptGroup us ds grp(source_stateKeys st))active(source_stateCtorNfs st))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_INST_CACHE;SOURCE_STATEKEYS;SOURCE_STATECTORNFS] THEN
  MATCH_MP_TAC SOURCE_KEYS_ACCEPT_GROUP THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_INST_CACHE];
    MATCH_MP_TAC SOURCE_POS_INST_KEY_RECORD_GROUP THEN EXISTS_TAC `ts:source_pos_tree list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_INST_CACHE_REUSE = prove
 (`!r env ctx key st.
   source_posInstRecordedCache r env ctx st /\ EX(source_nestKeyEq key)(source_stateKeys st) ==>
   source_posInstKeyRecord r env ctx(source_stateCtorNfs st)key`,
  REWRITE_TAC[SOURCE_POS_INST_CACHE;SOURCE_NEST_KEY_EQ_EXACT;GSYM EX_MEM;GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_positivity_instantiated_cache_gate_theorems=[
 "SOURCE_POS_INST_CACHE_REKEY",SOURCE_POS_INST_CACHE_REKEY;
 "SOURCE_POS_INST_KEY_RECORD_GROUP",SOURCE_POS_INST_KEY_RECORD_GROUP;
 "SOURCE_POS_INST_CACHE_ACCEPT",SOURCE_POS_INST_CACHE_ACCEPT;
 "SOURCE_POS_INST_CACHE_REUSE",SOURCE_POS_INST_CACHE_REUSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED CACHE GATE VERIFIED] %s\n%!" name)source_positivity_instantiated_cache_gate_theorems;;
