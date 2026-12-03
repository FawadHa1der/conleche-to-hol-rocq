(* Source-only arbitrary-fuel recursor/table connection. All original
   statements are preserved. The exact recorded values/environments are
   substituted literally, avoiding abbreviation-orientation assumptions.
   Actual local assumptions are selected from the tactic context. No new
   callback/common-fuel premise; uncompiled/unsealed. *)
(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_context_exact;;
open Source_anyfuel_container_history_actual_recursor_state_literal;;
open Source_anyfuel_prefix;;
open Source_anyfuel_projection_available_block_history_direct;;
open Source_block_metadata;;
open Source_block_tail;;
open Source_full_dispatch;;
open Source_rec_store;;
open Source_recognized_levels;;
open Source_table_records;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_LITERAL = prove
 (`!S priorval ds after pins base p mode anyFuel q blocks block np out.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\
   source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_blockShape np block=SOME p /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p(source_blockRawRec p)=INR q /\
   source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockTail(source_pureKnot mode anyFuel)block q=INR out /\
   source_anyFuelPrefix after pins out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_blockLevelParams p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECOGNIZED_BLOCK_LEVEL_PARAMS];ALL_TAC] THEN
  (source_context_tactic(fun local -> MP_TAC(local `source_checkBlockTail(source_pureKnot mode anyFuel)block q=INR out`))) THEN
  REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `isorts:(klevel list)list`
    (X_CHOOSE_THEN `generated:(constant_val#source_target_major#kexpr list)list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`ds:kdeclaration list`;
    `pins:nat_pin_set list`;`base:source_full_env`;`p:source_block_shape`;`mode:source_mode`;`anyFuel:num`;
    `q:source_block_pass`;`blocks:source_lfp_datum list`;
    `source_blockNestedBit(source_passShape q)(source_passKinds q)`;`block:constant_info list`;
    `generated:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_LITERAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
     (X_CHOOSE_THEN `gens:constant_val list` (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF])))))))) THEN
  SUBGOAL_THEN `source_flattenEnv (source_fullSetConsts(env_consts (source_consBlockRecsT(Env_find (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))(source_passShape q)0 generated (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))))(source_passEnv q))=(source_consBlockRecsT(Env_find (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))(source_passShape q)0 generated (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN
    ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T_TABLES;SOURCE_CONS_BLOCK_CTORS_TABLES];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`(source_graphRecReadings S (source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)])g(source_passReading q)generated):kname->(kname->num)->V`;`APPEND(blocks:source_lfp_datum list)[(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)]`] THEN
  MP_TAC(SPECL[`S:st_ops`;`(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs):source_lfp_datum`;`priorval:kname->(kname->num)->V`;
    `(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)):kname->(kname->num)->V`;`(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)):kname->(kname->num)->V`;
    `(source_graphRecReadings S (source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)])g(source_passReading q)generated):kname->(kname->num)->V`;`mode:source_mode`;`anyFuel:num`;`pins:nat_pin_set list`;
    `after:kdeclaration list`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;
    `q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;`source_positiveIndexLevels`;
    `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `APPEND(blocks:source_lfp_datum list)[(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)]`;`(source_fullSetConsts(env_consts (source_consBlockRecsT(Env_find (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))(source_passShape q)0 generated (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))))(source_passEnv q)):source_full_env`;`out:source_full_env`]
    SOURCE_ANYFUEL_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_DIRECT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[];REWRITE_TAC[]]);;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_LITERAL = prove
 (`!S priorval ds after pins base p mode anyFuel blocks block np out.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\
   source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_blockShape np block=SOME p /\ source_checkBlock(source_pureKnot mode anyFuel)base block p=INR out /\
   source_anyFuelPrefix after pins out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (source_context_tactic(fun local -> MP_TAC(local `source_checkBlock(source_pureKnot mode anyFuel)base block p=INR out`))) THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:source_block_pass` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_LITERAL) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_container_history_actual_block_tail_literal_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_LITERAL",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_LITERAL;
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_LITERAL",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_LITERAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_actual_block_tail_literal_theorems;;
