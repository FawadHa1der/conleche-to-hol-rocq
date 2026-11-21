(* The executed container guards and cache gate construct the precise
   current-stack or root-stack node used by the positivity derivation. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_instantiated_key_run;;
open Source_positivity_recorded_state;;
open Source_nested_container_run;;
open Source_former_parameters;;
let SOURCE_POS_INST_CONTAINER_RUN = prove
 (`!r env ctx rec prog dep kb e w n us st out.
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
   source_posInstRecordedCache r env ctx st /\
   (!prog' d a before q. source_posInstRecordedCache r env ctx before /\
     rec prog' d 0 a before=INR q ==>
     source_posInstRecordedCache r env ctx(SND(SND q)) /\
     ?ts. source_posInstDeriv r env ctx(SourcePosField prog' d 0 a(FST q)(FST(SND q)))ts /\
      source_posNodesIn r env ctx before(SND(SND q))ts) /\
   source_nestCont ctx r env rec prog kb n us(getAppArgs w)st=INR out ==>
   source_posInstRecordedCache r env ctx(SND out) /\
   ?ts. source_posInstDeriv r env ctx(SourcePosField prog dep kb e(FST out)w)ts /\ source_posNodesIn r env ctx st(SND out)ts`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`source_take np(getAppArgs w)`;
   `np:num`;`ty:kexpr`;`ni:num`;`st:source_nest_state`;`out:source_nest_kind#source_nest_state`]SOURCE_POS_INST_KEY_RUN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD] THEN ASM_MESON_TAC[];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `grp:(kname#kexpr)list`(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC))))] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `[SourcePosNode prog(source_nestWalkStack ctx prog(source_take np(getAppArgs w)))
    (SourceNestKey n us(source_take np(getAppArgs w)))grp ts]` THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `source_rootParams ctx(source_take np(getAppArgs w))` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_WALK_STACK] THENL
   [MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)4) THEN
    MAP_EVERY EXISTS_TAC[`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_ROOT_PARAMS;GSYM ALL_MEM]) THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `source_posInstDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog(source_take np(getAppArgs w)))us(source_take np(getAppArgs w))grp)ts` THEN
      ASM_REWRITE_TAC[SOURCE_NEST_WALK_STACK]];
    MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)3) THEN
    MAP_EVERY EXISTS_TAC[`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_posInstDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog(source_take np(getAppArgs w)))us(source_take np(getAppArgs w))grp)ts` THEN
    ASM_REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN ASM_MESON_TAC[]]);;
let source_positivity_instantiated_container_run_theorems=["SOURCE_POS_INST_CONTAINER_RUN",SOURCE_POS_INST_CONTAINER_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED CONTAINER RUN VERIFIED] %s\n%!" name)source_positivity_instantiated_container_run_theorems;;
