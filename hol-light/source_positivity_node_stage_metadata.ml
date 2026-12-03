(* Existing former coverage gives the exact positivity-stage name scope;
   each executed node instance fixes the selected datum's level arity. *)
open Con_leche;;
open Source_positivity_stage_scope;;
open Source_stored_lfp_state;;
open Source_positivity_node_group_run;;
open Source_container_instance_telescope;;
open Source_container_index_instances;;
open Source_stored_group_selection;;
let SOURCE_POS_STORED_FORMER_SCOPE = prove
 (`!S env cval blocks current roots.
   source_lfpFormerState S env cval(APPEND blocks[current]) /\ source_lfpNames current=roots ==>
   source_posFormerScope env blocks roots`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_FORMER_SCOPE] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`APPEND (blocks:source_lfp_datum list)[current]`;
   `n:kname`;`cv:constant_val`;`caps:ind_caps`]SOURCE_LFP_FORMER_STATE_FIND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `MEM(D:source_lfp_datum)(APPEND blocks[current])` THEN REWRITE_TAC[MEM_APPEND;MEM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC SUBST_ALL_TAC) THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN ASM_REWRITE_TAC[];
    DISJ1_TAC THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_NTH_OPTION_RUN;MEM_EL]]);;
let SOURCE_POS_NODE_LEVEL_ARITY = prove
 (`!S D env cval ctx r t.
   source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   (!n. MEM n(MAP FST(source_posGroup t)) <=> MEM n(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t ==>
   LENGTH(source_keyLevels(source_posKey t))=LENGTH(source_lfpLparams D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_NODE_GROUP_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
   source_lfpFormerSyntax D env /\ source_lfpLevelParams D env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env(source_lfpMember D n)n cv caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps) /\ cv_lparams cv=source_lfpLparams D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(source_posAnc t))`;`n:kname`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`cv:constant_val`;`caps:ind_caps`;
   `ni:num`;`ty:kexpr`]SOURCE_NEST_INDEX_INSTANCE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_positivity_node_stage_metadata_theorems=[
 "SOURCE_POS_STORED_FORMER_SCOPE",SOURCE_POS_STORED_FORMER_SCOPE;
 "SOURCE_POS_NODE_LEVEL_ARITY",SOURCE_POS_NODE_LEVEL_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE STAGE METADATA VERIFIED] %s\n%!" name)source_positivity_node_stage_metadata_theorems;;
