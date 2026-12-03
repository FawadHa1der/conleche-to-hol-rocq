(* Source-only connection through concrete static/table input proofs.
   All HOL quotations are unchanged. This derivative is uncompiled/unsealed. *)
(* Source-only separately named composition through the explicit graph-kit
   clauses adapter. Original archived source and every HOL statement remain
   unchanged; only OCaml provider/theorem bindings and export labels differ.
   This file has not been compiled or executed. *)
(* Literal block-tail completion: generated recursor installation produces
   the native pretable state, then the actual table fold derives all new
   projection laws.  The returned readings are the constructed graph
   readings, not a semantic oracle supplied by the caller. *)
open Con_leche;;
open Source_container_history_actual_recursor_state_inputs;;
open Source_projection_available_block_history_inputs;;
open Source_block_tail;;
open Source_block_metadata;;
open Source_rec_store;;
open Source_full_dispatch;;
open Source_table_records;;
open Source_recognized_levels;;
let SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_INPUTS = prove
 (`!S priorval ds after pins base p mode q blocks block np out.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_blockShape np block=SOME p /\
   source_checkBlockPass(source_core mode)base p(source_blockRawRec p)=INR q /\
   source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockTail(source_core mode)block q=INR out /\
   source_checkFullFold(source_core mode)pins source_fullEmpty after=INR out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_blockLevelParams p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECOGNIZED_BLOCK_LEVEL_PARAMS];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkBlockTail(source_core mode)block q=INR out`) THEN
  REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `isorts:(klevel list)list`
    (X_CHOOSE_THEN `generated:(constant_val#source_target_major#kexpr list)list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`ds:kdeclaration list`;
    `pins:nat_pin_set list`;`base:source_full_env`;`p:source_block_shape`;`mode:source_mode`;
    `q:source_block_pass`;`blocks:source_lfp_datum list`;
    `source_blockNestedBit(source_passShape q)(source_passKinds q)`;`block:constant_info list`;
    `generated:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_INPUTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
     (X_CHOOSE_THEN `gens:constant_val list` (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF])))))))) THEN
  ABBREV_TAC `normalEnv=source_flattenEnv(source_passEnv q)` THEN
  ABBREV_TAC `normalval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)` THEN
  ABBREV_TAC `ctorval=source_recordedCtorReadings S priorval(source_flattenEnv base)normalval normalEnv
    ctx source_positiveIndexLevels(source_passShape q)outs` THEN
  ABBREV_TAC `ctorEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv` THEN
  ABBREV_TAC `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs` THEN
  ABBREV_TAC `preEnv=source_consBlockRecsT(Env_find ctorEnv)(source_passShape q)0 generated ctorEnv` THEN
  ABBREV_TAC `preFull=source_fullSetConsts(env_consts preEnv)(source_passEnv q)` THEN
  ABBREV_TAC `finalval=source_graphRecReadings S ctorval ctorEnv(APPEND blocks[current])g(source_passReading q)generated` THEN
  SUBGOAL_THEN `source_flattenEnv preFull=preEnv` ASSUME_TAC THENL
   [EXPAND_TAC "preFull" THEN MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN
    EXPAND_TAC "preEnv" THEN EXPAND_TAC "ctorEnv" THEN
    ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T_TABLES;SOURCE_CONS_BLOCK_CTORS_TABLES];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`finalval:kname->(kname->num)->V`;`APPEND(blocks:source_lfp_datum list)[current]`] THEN
  MP_TAC(SPECL[`S:st_ops`;`current:source_lfp_datum`;`priorval:kname->(kname->num)->V`;
    `normalval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
    `finalval:kname->(kname->num)->V`;`mode:source_mode`;`pins:nat_pin_set list`;
    `after:kdeclaration list`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;
    `q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;`source_positiveIndexLevels`;
    `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `APPEND(blocks:source_lfp_datum list)[current]`;`preFull:source_full_env`;`out:source_full_env`]
    SOURCE_AVAILABLE_ACCEPTED_BLOCK_TABLE_HISTORY_INPUTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[];REWRITE_TAC[]]);;
let SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_INPUTS = prove
 (`!S priorval ds after pins base p mode blocks block np out.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_blockShape np block=SOME p /\ source_checkBlock(source_core mode)base block p=INR out /\
   source_checkFullFold(source_core mode)pins source_fullEmpty after=INR out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_checkBlock(source_core mode)base block p=INR out`) THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:source_block_pass` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_INPUTS) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_history_actual_block_tail_inputs_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_INPUTS",SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_TAIL_INPUTS;
 "SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_INPUTS",SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL BLOCK HISTORY CLAUSES VERIFIED] %s\n%!" name)source_container_history_actual_block_tail_inputs_theorems;;
