(* Any actual stored candidate supplies the canonical extended node
   context. The true installed carrier is its immediate specialization. *)
open Con_leche;;
open Source_positivity_node_group_run;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_stack_variables;;
open Source_parameter_key_context;;
open Source_fitted_group_context;;
open Source_stored_group_selection;;
open Source_stored_lfp_data;;
let SOURCE_POS_NODE_CANDIDATE_STACK = prove
 (`!S D env cval phi r ctx base t rho X.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup t)) ==> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t))))
    (source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho))X ==>
   GSat S cval env(source_variableContext(source_posStackVariables ctx
    (source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))base))phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_NODE_GROUP_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `ni:num`
   (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_posGroupInstances ctx(source_posAnc t)(source_keyLevels(source_posKey t))
    (source_keyArgs(source_posKey t))(source_posGroup t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_INST_NODE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_GROUP] THEN
  UNDISCH_TAC `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho` THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
   `source_hiAt ctx(LENGTH(source_posAnc t))`;`source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;
   `n:kname`;`source_lfpMember D n`;`ni:num`;`ty:kexpr`;`source_nestFrameMates ctx n`;`source_posGroup t`;
   `source_posStackVariables ctx(source_posAnc t)base`;`phi:kname->num`;`rho:num->V`;`X:num->V`]
    SOURCE_LFP_FITTED_GROUP_CONTEXT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH] THEN REPEAT CONJ_TAC THEN
   ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_SPINE_FIT_LENGTH;LENGTH_MAP;ALL_MEM];SIMP_TAC[]]);;
let SOURCE_POS_NODE_TRUE_STACK = prove
 (`!S D env cval phi r ctx base t rho.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup t)) ==> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho ==>
   GSat S cval env(source_variableContext(source_posStackVariables ctx
    (source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))base))phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)
     (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
      (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho))
     (source_posGroup t))rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_POS_NODE_CANDIDATE_STACK THEN
  EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CARRIER_TYPED]);;
let source_positivity_candidate_stack_theorems=[
 "SOURCE_POS_NODE_CANDIDATE_STACK",SOURCE_POS_NODE_CANDIDATE_STACK;
 "SOURCE_POS_NODE_TRUE_STACK",SOURCE_POS_NODE_TRUE_STACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CANDIDATE STACK VERIFIED] %s\n%!" name)source_positivity_candidate_stack_theorems;;
