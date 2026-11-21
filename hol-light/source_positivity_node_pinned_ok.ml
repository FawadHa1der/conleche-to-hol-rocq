(* The actual node's executed index guard constructs the pinned clause
   at every checked admissible key frame, before current constructors. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_derivation;;
open Source_parameter_key_context;;
open Source_positivity_node_index_domains;;
open Source_lfp_pinned_clause;;
open Source_container_index_agreement;;
let SOURCE_POS_NODE_PINNED_OK = prove
 (`!S D env cval phi r ctx t vars rho rho'.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   (!n. MEM n(MAP FST(source_posGroup t)) <=> MEM n(source_lfpNames D)) /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))vars rho /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(source_posAnc t)))(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH(source_posAnc t))))rho rho' ==>
   c_ncOk(st_core S)
    (source_lfpPinnedClause S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
      (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho')))
    (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCore S D /\
    source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];
      MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
       (source_hiAt ctx(LENGTH(source_posAnc t)))vars rho`) THEN
      REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_PINNED_OK THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`t:source_pos_tree`;`vars:kexpr list`;
   `rho:num->V`;`rho':num->V`]SOURCE_POS_NODE_INDEX_DOMAINS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN MESON_TAC[SOURCE_TELE_EQ_TOWER]);;
let source_positivity_node_pinned_ok_theorems=[
 "SOURCE_POS_NODE_PINNED_OK",SOURCE_POS_NODE_PINNED_OK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE PINNED OK VERIFIED] %s\n%!" name)source_positivity_node_pinned_ok_theorems;;
