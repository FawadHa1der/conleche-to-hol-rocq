(* The real instantiated node fixes every member's index telescope across
   admissible ancestor valuations by its executed N2 guard. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_node_group_run;;
open Source_parameter_key_context;;
open Source_recorded_group_index_domains;;
let SOURCE_POS_NODE_INDEX_DOMAINS = prove
 (`!S D env cval phi r ctx t vars rho rho'.
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   (!n. MEM n(MAP FST(source_posGroup t)) <=> MEM n(source_lfpNames D)) /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))vars rho /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(source_posAnc t)))(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH(source_posAnc t))))rho rho' ==>
   !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho')
     (source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_NODE_GROUP_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `LENGTH(source_keyArgs(source_posKey t))=LENGTH(source_lfpParams D) /\
    ALL(source_frame(source_hiAt ctx(LENGTH(source_posAnc t))))(source_keyArgs(source_posKey t))` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_hiAt ctx(LENGTH(source_posAnc t)))vars rho`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[SOURCE_SPINE_FIT_LENGTH;LENGTH_MAP;ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`D:source_lfp_datum`;`ctx:source_nest_ctx`;
   `source_hiAt ctx(LENGTH(source_posAnc t))`;`n:kname`;`source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;
   `ni:num`;`ty:kexpr`;`source_nestFrameMates ctx n`;`source_posGroup t`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]
    SOURCE_LFP_RECORDED_GROUP_INDEX_DOMAINS) THEN ASM_REWRITE_TAC[]);;
let source_positivity_node_index_domains_theorems=[
 "SOURCE_POS_NODE_INDEX_DOMAINS",SOURCE_POS_NODE_INDEX_DOMAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE INDEX DOMAINS VERIFIED] %s\n%!" name)source_positivity_node_index_domains_theorems;;
