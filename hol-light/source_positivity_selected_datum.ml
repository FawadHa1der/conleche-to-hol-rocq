(* Forest occurrences use the same concrete stored-datum choice as the
   generated recursor. Outside keys force the selected datum to be prior. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_node_frames;;
open Source_positivity_outside_keys;;
open Source_stored_datum_choice;;
open Source_stored_mutual_choice;;
let SOURCE_POS_DATUM = new_definition
 `source_posDatum blocks current rows b=if b=0 then current else
   source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey(source_posIndexedNode rows b)))`;;
let SOURCE_POS_NODE_SELECTED_DATUM = prove
 (`!S env cval blocks current r ctx t.
   source_lfpFormerState S env cval(APPEND blocks[current]) /\ source_ctxFind ctx=Env_find env /\
   source_lfpNames current=source_ctxNames ctx /\ source_posNodeFrame r env ctx t /\ source_posOutsideKey ctx t ==>
   let D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)) in
   MEM D blocks /\ source_lfpFormerRecord S D env cval /\
   MEM(source_keyName(source_posKey t))(source_lfpNames D) /\
   (!n. MEM n(MAP FST(source_posGroup t)) <=> MEM n(source_lfpNames D))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `current:source_lfp_datum`;`r:source_calls`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_NODE_PRIOR_DATUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))(APPEND blocks[current]) /\
    MEM(source_keyName(source_posKey t))(source_lfpNames(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))))`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STORED_DATUM] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `D:source_lfp_datum` THEN
    ASM_REWRITE_TAC[MEM_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))env cval`
   ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))=source_lfpNames D`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_RECORD_NAMES_AGREE THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_keyName(source_posKey t)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `MEM(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))(APPEND blocks[current])` THEN
  REWRITE_TAC[MEM_APPEND;MEM] THEN DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC SUBST_ALL_TAC) THEN
  ASM_MESON_TAC[SOURCE_POS_OUTSIDE_KEY]);;
let source_positivity_selected_datum_theorems=[
 "SOURCE_POS_NODE_SELECTED_DATUM",SOURCE_POS_NODE_SELECTED_DATUM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED DATUM VERIFIED] %s\n%!" name)source_positivity_selected_datum_theorems;;
