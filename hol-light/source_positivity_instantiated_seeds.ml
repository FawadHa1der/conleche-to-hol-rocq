(* The actual class-seed loop builds recorded root frames for every seed.
   Only the seed's syntactic parameter count is an input; the real fueled
   walk supplies all recursive callback and cache preservation facts. *)
open Con_leche;;
open Source_nest_root;;
open Source_positivity_instantiated_seed_key;;
open Source_positivity_instantiated_cache;;
open Source_positivity_recorded_state;;
open Source_positivity_recorded_ctor_rows;;
let SOURCE_POS_INST_SEEDS = prove
 (`!seeds r env ctx st out.
   ALL(\seed. LENGTH(source_keyArgs(FST seed))=SND seed)seeds /\
   source_posInstRecordedCache r env ctx st /\ source_nestSeeds r env ctx seeds st=INR out ==>
   source_posInstRecordedCache r env ctx out /\
   ALL(\seed. source_posInstKeyRecord r env ctx(source_stateCtorNfs out)(FST seed))seeds /\
   source_posNodesIn r env ctx st out[]`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_SEEDS;injectivity "sum";ALL] THEN MESON_TAC[SOURCE_POS_NODES_IN_NIL];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "seed_induction") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_SEEDS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `source_seedFuelGo 1024(source_keyArgs(FST(h:source_nest_key#num)))`;
   `FST(h:source_nest_key#num)`;`SND(h:source_nest_key#num)`;`SND(x:num#kexpr)`;`FST(x:num#kexpr)`;
   `st:source_nest_state`;`x':source_nest_kind#source_nest_state`]SOURCE_POS_INST_SEED_KEY) THEN
  ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  REMOVE_THEN "seed_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `SND(x':source_nest_kind#source_nest_state)`;`out:source_nest_state`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_INST_KEY_RECORD_MONO THEN
    EXISTS_TAC `source_stateCtorNfs(SND(x':source_nest_kind#source_nest_state))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_POS_NODES_IN_MEM THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`[]:source_pos_tree list`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`st:source_nest_state`;
      `SND(x':source_nest_kind#source_nest_state)`;`out:source_nest_state`;
      `[]:source_pos_tree list`;`[]:source_pos_tree list`]SOURCE_POS_NODES_IN_TRANS) THEN
    ASM_REWRITE_TAC[APPEND]]);;
let source_positivity_instantiated_seeds_theorems=["SOURCE_POS_INST_SEEDS",SOURCE_POS_INST_SEEDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED SEEDS VERIFIED] %s\n%!" name)source_positivity_instantiated_seeds_theorems;;
