(* The later class-seed traversal preserves the same retained normal-form
   invariant, using the actual seed fuel and the complete positivity walk. *)
open Con_leche;;
open Source_range_walk_state;;
open Source_normal_seed_state;;
let SOURCE_NEST_SEEDS_RANGE_STATE = prove
 (`!seeds r env stored ctx st out.
   source_whnfFrames r env /\ source_envScoped stored /\ source_ctxFind ctx=Env_find stored /\
   ALL(\a. source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\ source_nfsRange(source_ctxNumParams ctx) st /\
   ALL(\seed. ALL(source_frame(source_hiAt ctx 0))(source_keyArgs(FST seed)))seeds /\
   source_nestSeeds r env ctx seeds st=INR out ==> source_nfsRange(source_ctxNumParams ctx) out`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_SEEDS;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_SEEDS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nfsRange(source_ctxNumParams ctx)(SND(x':source_nest_kind#source_nest_state))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CONT_KEY_RANGE_STATE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`stored:kenv`;
      `source_seedFuelGo 1024(source_keyArgs(FST(h:source_nest_key#num)))`;`[]:source_nest_hole list`;`0`;
      `source_keyName(FST(h:source_nest_key#num))`;`source_keyLevels(FST(h:source_nest_key#num))`;
      `source_keyArgs(FST(h:source_nest_key#num))`;`SND(h:source_nest_key#num)`;`FST(x:num#kexpr)`;`SND(x:num#kexpr)`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[SOURCE_NEST_STACK_RANGE;ALL;LENGTH;SOURCE_NEST_KEY_REBUILD;PAIR] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_NEST_POS_RANGE_STATE THEN
    MAP_EVERY EXISTS_TAC[`source_seedFuelGo 1024(source_keyArgs(FST(h:source_nest_key#num)))`;
      `r:source_calls`;`env:kenv`;`stored:kenv`;`prog':source_nest_hole list`;`dep:num`;`0`;
      `e:kexpr`;`before:source_nest_state`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NEST_STACK_RANGE];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`stored:kenv`;`ctx:source_nest_ctx`;
    `SND(x':source_nest_kind#source_nest_state)`;`out:source_nest_state`]) THEN ASM_REWRITE_TAC[]);;
let source_range_seed_state_theorems=[
 "SOURCE_NEST_SEEDS_RANGE_STATE",SOURCE_NEST_SEEDS_RANGE_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE SEED STATE VERIFIED] %s\n%!" name)source_range_seed_state_theorems;;
