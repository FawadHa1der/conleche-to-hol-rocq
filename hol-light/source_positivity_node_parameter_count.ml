(* The selected stored datum gives the parameter count of the actual
   leaf query, including the empty constructor-list branch. *)
open Con_leche;;
open Source_positivity_node_container_keys;;
open Source_stored_container_parameters;;
open Source_stored_lfp_state;;
open Source_stored_group_selection;;
let SOURCE_POS_NODE_PARAMETER_COUNT = prove
 (`!S D env cval ctx t.
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_ctxFind ctx=Env_find env /\
   MEM(source_keyName(source_posKey t))(source_lfpNames D) /\ source_posContainerKey ctx t ==>
   LENGTH(source_keyArgs(source_posKey t))=LENGTH(source_lfpParams D)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_CONTAINER_KEY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`source_keyName(source_posKey t)`]SOURCE_LFP_MEMBER_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env(source_lfpMember D(source_keyName(source_posKey t)))
    (source_keyName(source_posKey t))cv caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN MAP_EVERY EXISTS_TAC
   [`S:st_ops`;`env:kenv`;`ctx:source_nest_ctx`;`source_keyName(source_posKey t)`;
    `cv:constant_val`;`caps:ind_caps`;`source_lfpMember D(source_keyName(source_posKey t))`;`cs:(constant_val#num)list`] THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_node_parameter_count_theorems=["SOURCE_POS_NODE_PARAMETER_COUNT",SOURCE_POS_NODE_PARAMETER_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE PARAMETER COUNT VERIFIED] %s\n%!" name)source_positivity_node_parameter_count_theorems;;
