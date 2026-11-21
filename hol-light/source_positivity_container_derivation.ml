(* The executed container guards and cache gate construct the precise
   current-stack or root-stack node used by the positivity derivation. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_key_derivation;;
open Source_nested_container_run;;
open Source_former_parameters;;
let SOURCE_POS_CONTAINER_RUN_DERIVATION = prove
 (`!r env ctx rec prog dep kb e w n us st out.
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
   source_keysAll(source_posCachedFrame r env ctx)st /\
   (!prog' d a before q. source_keysAll(source_posCachedFrame r env ctx)before /\
     rec prog' d 0 a before=INR q ==>
     source_keysAll(source_posCachedFrame r env ctx)(SND(SND q)) /\
     ?ts. source_posDeriv r env ctx(SourcePosField prog' d 0 a(FST q)(FST(SND q)))ts) /\
   source_nestCont ctx r env rec prog kb n us(getAppArgs w)st=INR out ==>
   source_keysAll(source_posCachedFrame r env ctx)(SND out) /\
   ?ts. source_posDeriv r env ctx(SourcePosField prog dep kb e(FST out)w)ts`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`source_take np(getAppArgs w)`;
   `np:num`;`ty:kexpr`;`st:source_nest_state`;`out:source_nest_kind#source_nest_state`]SOURCE_POS_KEY_RUN_DERIVATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `grp:(kname#kexpr)list`(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC))))] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `source_rootParams ctx(source_take np(getAppArgs w))` THENL
   [EXISTS_TAC `[SourcePosNode prog[](SourceNestKey n us(source_take np(getAppArgs w)))grp ts]` THEN
    MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_DERIV_RULES)4) THEN
    MAP_EVERY EXISTS_TAC[`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_ROOT_PARAMS;GSYM ALL_MEM]) THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `source_posDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog(source_take np(getAppArgs w)))us(source_take np(getAppArgs w))grp)ts` THEN
      ASM_REWRITE_TAC[SOURCE_NEST_WALK_STACK]];
    EXISTS_TAC `[SourcePosNode prog prog(SourceNestKey n us(source_take np(getAppArgs w)))grp ts]` THEN
    MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_DERIV_RULES)3) THEN
    MAP_EVERY EXISTS_TAC[`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_posDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog(source_take np(getAppArgs w)))us(source_take np(getAppArgs w))grp)ts` THEN
    ASM_REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN ASM_MESON_TAC[]]);;
let source_positivity_container_derivation_theorems=["SOURCE_POS_CONTAINER_RUN_DERIVATION",SOURCE_POS_CONTAINER_RUN_DERIVATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CONTAINER DERIVATION VERIFIED] %s\n%!" name)source_positivity_container_derivation_theorems;;
