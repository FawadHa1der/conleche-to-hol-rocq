(* The executed key gate returns a node whose frame and descendants are
   recorded in the actual output table, on both cache hits and fresh walks. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_instantiated_fresh;;
open Source_positivity_instantiated_cache;;
open Source_positivity_instantiated_cache_gate;;
open Source_positivity_recorded_state;;
open Source_positivity_recorded_frames;;
open Source_nested_container_run;;
let SOURCE_POS_INST_KEY_RUN = prove
 (`!r env ctx rec prog kb n us ds np cty ni st out.
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,cty) /\
   LENGTH ds=np /\ source_posInstRecordedCache r env ctx st /\
   (!prog' d e before q. source_posInstRecordedCache r env ctx before /\ rec prog' d 0 e before=INR q ==>
     source_posInstRecordedCache r env ctx(SND(SND q)) /\
     ?ts. source_posInstDeriv r env ctx(SourcePosField prog' d 0 e(FST q)(FST(SND q)))ts /\
       source_posNodesIn r env ctx before(SND(SND q))ts) /\
   source_nestContKey ctx r env rec prog kb n us ds np cty st=INR out ==>
   FST out=SourceNested(~(kb=0)) /\ source_posInstRecordedCache r env ctx(SND out) /\
   ?grp ts. MEM n(MAP FST grp) /\ (~source_rootParams ctx ds ==> source_nthOption grp 0=SOME(n,cty)) /\
    source_posInstDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog ds)us ds grp)ts /\
    source_posNodesIn r env ctx st(SND out)
     [SourcePosNode prog(source_nestWalkStack ctx prog ds)(SourceNestKey n us ds)grp ts]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_KEY_RUN] THEN STRIP_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`SourceNestKey n us ds`;`st:source_nest_state`]
     SOURCE_POS_INST_CACHE_REUSE) THEN
    ASM_REWRITE_TAC[SOURCE_POS_INST_KEY_RECORD;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN
    DISCH_THEN(X_CHOOSE_THEN `grp:(kname#kexpr)list`(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[FST;SND;SOURCE_NEST_WALK_STACK] THEN
    MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_POS_NODES_IN_NODE THEN ASM_REWRITE_TAC[SOURCE_KEYLEVELS;SOURCE_KEYARGS;SOURCE_POS_NODES_IN] THEN
    EXISTS_TAC `[]:source_nest_ctor_nf list` THEN REWRITE_TAC[APPEND_NIL];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
     `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
     `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`np:num`;`cty:kexpr`;`ni:num`;
     `st:source_nest_state`;`out:source_nest_kind#source_nest_state`]SOURCE_POS_INST_FRESH_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `grp:(kname#kexpr)list`(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_POS_NODES_IN_NODE THEN ASM_REWRITE_TAC[SOURCE_KEYLEVELS;SOURCE_KEYARGS]]);;
let source_positivity_instantiated_key_run_theorems=["SOURCE_POS_INST_KEY_RUN",SOURCE_POS_INST_KEY_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED KEY RUN VERIFIED] %s\n%!" name)source_positivity_instantiated_key_run_theorems;;
