(* An executed seed key uses the real fueled callback. Its finite frame
   and constructor records are retained even when the key was cached. *)
open Con_leche;;
open Source_nest_root;;
open Source_normal_seed_state;;
open Source_positivity_tree;;
open Source_positivity_instantiated_key_run;;
open Source_positivity_instantiated_fuel;;
open Source_positivity_instantiated_cache;;
open Source_positivity_recorded_state;;
open Source_positivity_recorded_frames;;
let SOURCE_POS_INST_KEY_RECORD_NODE = prove
 (`!r env ctx tbl key grp ts.
   source_posInstDeriv r env ctx(SourcePosFrame[](source_keyLevels key)(source_keyArgs key)grp)ts /\
   MEM(source_keyName key)(MAP FST grp) /\
   source_posTreeRecords r env ctx tbl[SourcePosNode[][]key grp ts] ==>
   source_posInstKeyRecord r env ctx tbl key`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_TREE_RECORDS;SOURCE_POS_NODES;APPEND_NIL;ALL;
   SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;SOURCE_POS_INST_KEY_RECORD] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_POS_INST_SEED_KEY = prove
 (`!r env ctx fuel key np cty ni st out.
   source_nestInstType ctx(source_hiAt ctx 0)key=INR(ni,cty) /\
   LENGTH(source_keyArgs key)=np /\ source_posInstRecordedCache r env ctx st /\
   source_nestContKey ctx r env(source_nestPos r env ctx fuel)[]0
    (source_keyName key)(source_keyLevels key)(source_keyArgs key)np cty st=INR out ==>
   source_posInstRecordedCache r env ctx(SND out) /\
   source_posInstKeyRecord r env ctx(source_stateCtorNfs(SND out))key /\
   source_posNodesIn r env ctx st(SND out)[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `source_nestPos r env ctx fuel`;`[]:source_nest_hole list`;`0`;
   `source_keyName key`;`source_keyLevels key`;`source_keyArgs key`;`np:num`;`cty:kexpr`;`ni:num`;
   `st:source_nest_state`;`out:source_nest_kind#source_nest_state`]SOURCE_POS_INST_KEY_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH;SOURCE_NEST_KEY_REBUILD] THEN MESON_TAC[SOURCE_POS_INST_FUEL_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NEST_WALK_STACK;COND_ID;SOURCE_NEST_KEY_REBUILD;SOURCE_POS_NODES_IN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `grp:(kname#kexpr)list`(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[SOURCE_POS_TREE_RECORDS_NIL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_INST_KEY_RECORD_NODE THEN
    MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN ASM_MESON_TAC[];
    EXISTS_TAC `more:source_nest_ctor_nf list` THEN REFL_TAC]);;
let source_positivity_instantiated_seed_key_theorems=[
 "SOURCE_POS_INST_KEY_RECORD_NODE",SOURCE_POS_INST_KEY_RECORD_NODE;
 "SOURCE_POS_INST_SEED_KEY",SOURCE_POS_INST_SEED_KEY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED SEED KEY VERIFIED] %s\n%!" name)source_positivity_instantiated_seed_key_theorems;;
