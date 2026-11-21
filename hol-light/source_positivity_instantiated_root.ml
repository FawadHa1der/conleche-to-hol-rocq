(* The actual root pass builds the same finite forests with every node and
   root constructor recorded in its final table. The callback is the real
   crest-dependent fueled checker and all callback obligations are proved. *)
open Con_leche;;
open Source_nest_root;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_instantiated_ctors;;
open Source_positivity_recorded_ctor_rows;;
open Source_positivity_instantiated_fuel;;
open Source_positivity_instantiated_cache;;
open Source_positivity_recorded_state;;
open Source_positivity_recorded_frames;;
let SOURCE_POS_INST_CHECKED_CTORS = prove
 (`!cs r env ctx prog hi us ds names holes st out.
   source_posInstRecordedCache r env ctx st /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))
    prog hi us ds names holes cs st=INR out ==>
   source_posInstRecordedCache r env ctx(SND out) /\
   ?ts. source_posInstDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)ts /\
    source_posNodesIn r env ctx st(SND out)ts /\
    source_posCtorRecords r env ctx(source_stateCtorNfs(SND out))prog hi us ds names holes cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `source_posInstRecordedCache r env ctx`;
   `\crest:kexpr. source_nestPos r env ctx(source_whnfWalkFuel crest)`;
   `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `st:source_nest_state`;`out:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_POS_INST_CTORS_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [MESON_TAC[SOURCE_POS_INST_CACHE_GROW];MESON_TAC[SOURCE_POS_INST_FUEL_RUN]];REWRITE_TAC[]]);;
let SOURCE_POS_INST_ROOT_RUN = prove
 (`!css r env ctx holes st out.
   source_posInstRecordedCache r env ctx st /\ source_nestRoot r env ctx holes css st=INR out ==>
   source_posInstRecordedCache r env ctx(SND out) /\
   ?forests. ALL2(\cs ts. source_posInstDeriv r env ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests /\
    source_posNodesIn r env ctx st(SND out)(source_flat forests) /\
    ALL(source_posCtorRecords r env ctx(source_stateCtorNfs(SND out))[](source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes)css`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum"] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SND];EXISTS_TAC `[]:(source_pos_tree list)list` THEN REWRITE_TAC[ALL2;ALL;SOURCE_FLAT] THEN
      MATCH_MP_TAC SOURCE_POS_NODES_IN_NIL THEN ASM_MESON_TAC[SND]];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "root_induction") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`h:(constant_val#num)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `[]:source_nest_hole list`;`source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;
   `source_ctxNames ctx`;`holes:kexpr list`;`st:source_nest_state`;
   `x:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_POS_INST_CHECKED_CTORS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "root_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
   `SND(x:(source_nest_kind list#kexpr)list#source_nest_state)`;
   `x':((source_nest_kind list#kexpr)list)list#source_nest_state`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `SND(out:((source_nest_kind list#kexpr)list)list#source_nest_state)=SND(x':((source_nest_kind list#kexpr)list)list#source_nest_state)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SND];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `CONS(ts:source_pos_tree list)forests` THEN ASM_REWRITE_TAC[ALL2;ALL;SOURCE_FLAT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_NODES_IN_TRANS THEN EXISTS_TAC `SND(x:(source_nest_kind list#kexpr)list#source_nest_state)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_CTOR_RECORDS_MONO THEN EXISTS_TAC `source_stateCtorNfs(SND(x:(source_nest_kind list#kexpr)list#source_nest_state))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_NODES_IN_MEM THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`source_flat(forests:(source_pos_tree list)list)`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_INST_EMPTY_ROOT = prove
 (`!r env ctx holes css out. source_nestRoot r env ctx holes css source_emptyNestState=INR out ==>
   source_posInstRecordedCache r env ctx(SND out) /\
   ?forests. ALL2(\cs ts. source_posInstDeriv r env ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests /\
    source_posNodesIn r env ctx source_emptyNestState(SND out)(source_flat forests) /\
    ALL(source_posCtorRecords r env ctx(source_stateCtorNfs(SND out))[](source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes)css`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_POS_INST_ROOT_RUN THEN
  ASM_REWRITE_TAC[SOURCE_POS_INST_CACHE_EMPTY]);;
let source_positivity_instantiated_root_theorems=[
 "SOURCE_POS_INST_CHECKED_CTORS",SOURCE_POS_INST_CHECKED_CTORS;
 "SOURCE_POS_INST_ROOT_RUN",SOURCE_POS_INST_ROOT_RUN;
 "SOURCE_POS_INST_EMPTY_ROOT",SOURCE_POS_INST_EMPTY_ROOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED ROOT VERIFIED] %s\n%!" name)source_positivity_instantiated_root_theorems;;
