(* A successful actual frame records all its constructors and every
   descendant node, preserving the exact finite positivity forest. *)
open Con_leche;;
open Source_nest_frames;;
open Source_positivity_tree;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_instantiated_ctors;;
open Source_positivity_recorded_frames;;
open Source_positivity_recorded_state;;
let SOURCE_POS_INST_FRAME_RUN = prove
 (`!r env ctx P rec prog us ds n cty grp st st'.
   P st /\ source_posGroupInstances ctx prog us ds grp /\
   (!before after. P before /\ source_stateKeys before=source_stateKeys after /\
     (!nf. MEM nf(source_stateCtorNfs before) ==> MEM nf(source_stateCtorNfs after)) ==> P after) /\
   (!prog' d e before q. P before /\ rec prog' d 0 e before=INR q ==>
     P(SND(SND q)) /\ ?ts. source_posInstDeriv r env ctx(SourcePosField prog' d 0 e(FST q)(FST(SND q)))ts /\
       source_posNodesIn r env ctx before(SND(SND q))ts) /\
   source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
   source_nestFrame ctx r env rec prog(source_hiAt ctx(LENGTH prog))us ds(LENGTH ds)grp st=INR st' ==>
   P st' /\ ?ts. source_posInstDeriv r env ctx(SourcePosFrame prog us ds grp)ts /\
    source_posNodesIn r env ctx st st' ts /\ source_posFrameRecords r env ctx(source_stateCtorNfs st')prog us ds grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestFrame ctx r env rec prog(source_hiAt ctx(LENGTH prog))us ds(LENGTH ds)grp st=INR st'` THEN
  REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cs:(constant_val#num)list`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `P:source_nest_state->bool`;
   `\unused:kexpr. (rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state)))`;
   `source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)`;
   `us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
   `source_mapIdx(\i p:kname#kexpr. EFVar(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+i)(SND p))grp`;
   `st:source_nest_state`;`q:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_POS_INST_CTORS_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK] THEN ASM_MESON_TAC[];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC))] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];EXISTS_TAC `ts:source_pos_tree list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)5) THEN
    MAP_EVERY EXISTS_TAC[`n:kname`;`cty:kexpr`;`cs:(constant_val#num)list`;`ty:kexpr`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_POS_FRAME_RECORDS] THEN X_GEN_TAC `cs':(constant_val#num)list` THEN DISCH_TAC THEN
    SUBGOAL_THEN `cs':(constant_val#num)list=cs` SUBST1_TAC THENL
     [ASM_MESON_TAC[injectivity "sum"];ASM_MESON_TAC[]]]);;
let source_positivity_instantiated_frame_run_theorems=["SOURCE_POS_INST_FRAME_RUN",SOURCE_POS_INST_FRAME_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED FRAME RUN VERIFIED] %s\n%!" name)source_positivity_instantiated_frame_run_theorems;;
