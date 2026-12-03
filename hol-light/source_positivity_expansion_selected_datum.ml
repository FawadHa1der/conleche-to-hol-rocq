(* Forest occurrences use the same concrete stored-datum choice as the
   generated recursor. Outside keys force the selected datum to be prior. *)
open Con_leche;;
open Source_block_telescope;;
open Source_stored_lfp_state;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_node_frames;;
open Source_positivity_outside_keys;;
open Source_stored_datum_choice;;
open Source_stored_mutual_choice;;
open Source_positivity_expansion_frame_selection;;
open Source_positivity_container_positive;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_names;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
let SOURCE_POS_EXPANSION_NODE_SELECTED_DATUM = prove
 (`!S env cval blocks current r ctx t.
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\
   source_lfpNames current=source_ctxNames ctx /\ source_posNodeFrame r env ctx t /\ source_posOutsideKey ctx t /\
   source_posPositiveContainerKey ctx t ==>
   let D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)) in
   MEM D blocks /\ source_lfpFormerRecord S D env cval /\
   MEM(source_keyName(source_posKey t))(source_lfpNames D) /\
   (!n. MEM n(MAP FST(source_posGroup t)) <=> MEM n(source_lfpNames D))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `?local. source_nestContainer ctx(source_keyName(source_posKey t))=
    SOME(LENGTH(source_keyArgs(source_posKey t)),local) /\ 0<LENGTH(source_keyArgs(source_posKey t))`
   (X_CHOOSE_THEN `local:(constant_val#num)list` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_POS_POSITIVE_CONTAINER_KEY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
   `r:source_calls`;`ctx:source_nest_ctx`;`source_posAnc t`;`source_keyLevels(source_posKey t)`;
   `source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posKids t`;`source_keyName(source_posKey t)`;
   `LENGTH(source_keyArgs(source_posKey t))`;`local:(constant_val#num)list`]SOURCE_POS_EXPANSION_FRAME_STORED_MEMBER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_POS_NODE_FRAME;SOURCE_POS_OUTSIDE_KEY];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `cv:constant_val`
   (X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(source_keyName(source_posKey t))(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))(APPEND blocks[current]) /\
    MEM(source_keyName(source_posKey t))(source_lfpNames(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))))`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STORED_DATUM] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `D:source_lfp_datum` THEN
    ASM_REWRITE_TAC[MEM_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))env cval`
   ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))=source_lfpNames D`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_RECORD_NAMES_AGREE THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_keyName(source_posKey t)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `MEM(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)))(APPEND blocks[current])` THEN
  REWRITE_TAC[MEM_APPEND;MEM] THEN DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC SUBST_ALL_TAC) THEN
  ASM_MESON_TAC[SOURCE_POS_OUTSIDE_KEY]);;
let source_positivity_expansion_selected_datum_theorems=[
 "SOURCE_POS_EXPANSION_NODE_SELECTED_DATUM",SOURCE_POS_EXPANSION_NODE_SELECTED_DATUM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXPANSION SELECTED DATUM VERIFIED] %s\n%!" name)source_positivity_expansion_selected_datum_theorems;;
