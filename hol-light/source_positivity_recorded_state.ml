(* The exact state relation needed by the node/constructor-table bridge:
   records only append, and every extracted node is covered at the output. *)
open Con_leche;;
open Source_positivity_recorded_frames;;
let SOURCE_POS_NODES_IN = new_definition
 `source_posNodesIn r env ctx st st' ts <=>
   (?more. source_stateCtorNfs st'=APPEND(source_stateCtorNfs st)more) /\
   source_posTreeRecords r env ctx(source_stateCtorNfs st')ts`;;
let SOURCE_POS_NODES_IN_NIL = prove
 (`!r env ctx st st'. source_stateCtorNfs st'=source_stateCtorNfs st ==>
   source_posNodesIn r env ctx st st'[]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_POS_NODES_IN;SOURCE_POS_TREE_RECORDS_NIL] THEN
  EXISTS_TAC `[]:source_nest_ctor_nf list` THEN ASM_REWRITE_TAC[APPEND_NIL]);;
let SOURCE_POS_NODES_IN_GROW = prove
 (`!r env ctx st mid out ts.
   source_posNodesIn r env ctx st mid ts /\
   (?more. source_stateCtorNfs out=APPEND(source_stateCtorNfs mid)more) ==>
   source_posNodesIn r env ctx st out ts`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_NODES_IN] THEN STRIP_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `APPEND(more:source_nest_ctor_nf list)more'` THEN ASM_REWRITE_TAC[APPEND_ASSOC];
    MATCH_MP_TAC SOURCE_POS_TREE_RECORDS_MONO THEN EXISTS_TAC `source_stateCtorNfs mid` THEN
    ASM_REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]]);;
let SOURCE_POS_NODES_IN_TRANS = prove
 (`!r env ctx st mid out ts ts'.
   source_posNodesIn r env ctx st mid ts /\ source_posNodesIn r env ctx mid out ts' ==>
   source_posNodesIn r env ctx st out(APPEND ts ts')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posNodesIn r env ctx st out ts` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_NODES_IN_GROW THEN EXISTS_TAC `mid:source_nest_state` THEN
    ASM_MESON_TAC[SOURCE_POS_NODES_IN];ALL_TAC] THEN
  UNDISCH_TAC `source_posNodesIn r env ctx st out ts` THEN
  UNDISCH_TAC `source_posNodesIn r env ctx mid out ts'` THEN
  REWRITE_TAC[SOURCE_POS_NODES_IN;SOURCE_POS_TREE_RECORDS_APPEND] THEN MESON_TAC[]);;
let SOURCE_POS_NODES_IN_NODE = prove
 (`!r env ctx st out occ anc key grp ts.
   source_posNodesIn r env ctx st out ts /\
   source_posFrameRecords r env ctx(source_stateCtorNfs out)anc(source_keyLevels key)(source_keyArgs key)grp ==>
   source_posNodesIn r env ctx st out[SourcePosNode occ anc key grp ts]`,
  REWRITE_TAC[SOURCE_POS_NODES_IN] THEN MESON_TAC[SOURCE_POS_TREE_RECORDS_NODE]);;
let SOURCE_POS_NODES_IN_LEFT = prove
 (`!r env ctx st mid out ts.
   source_stateCtorNfs st=source_stateCtorNfs mid /\ source_posNodesIn r env ctx mid out ts ==>
   source_posNodesIn r env ctx st out ts`,
  REWRITE_TAC[SOURCE_POS_NODES_IN] THEN MESON_TAC[]);;
let source_positivity_recorded_state_theorems=[
 "SOURCE_POS_NODES_IN_NIL",SOURCE_POS_NODES_IN_NIL;
 "SOURCE_POS_NODES_IN_GROW",SOURCE_POS_NODES_IN_GROW;
 "SOURCE_POS_NODES_IN_TRANS",SOURCE_POS_NODES_IN_TRANS;
 "SOURCE_POS_NODES_IN_NODE",SOURCE_POS_NODES_IN_NODE;
 "SOURCE_POS_NODES_IN_LEFT",SOURCE_POS_NODES_IN_LEFT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RECORDED STATE VERIFIED] %s\n%!" name)source_positivity_recorded_state_theorems;;
