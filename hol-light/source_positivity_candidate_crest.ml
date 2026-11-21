(* The actual node's checked constructor crest is typed under every
   stored candidate, in the canonical source-variable stack. *)
open Con_leche;;
open Source_positivity_candidate_stack;;
open Source_positivity_checked_frame_crest;;
open Source_positivity_stack_variables;;
open Source_positivity_instantiated_derivation;;
open Source_parameter_key_context;;
let SOURCE_POS_NODE_CANDIDATE_CREST = prove
 (`!S D env cval phi r ctx base t rho X cty crest ty u.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup t)) ==> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t))))
    (source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho))X /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST(source_posGroup t))(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(source_posAnc t))+i)(SND p))(source_posGroup t))cty=SOME crest /\
   source_call_infer r env(source_hiAt ctx(LENGTH(source_posAnc t))+LENGTH(source_posGroup t))crest=INR ty /\
   source_ensureSort r env(source_hiAt ctx(LENGTH(source_posAnc t))+LENGTH(source_posGroup t))ty=INR u ==>
   source_variableTypeAt S cval env phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho)
    (source_posStackVariables ctx(source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))
     (source_keyArgs(source_posKey t))(source_posGroup t))base)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posGroupInstances ctx(source_posAnc t)(source_keyLevels(source_posKey t))
    (source_keyArgs(source_posKey t))(source_posGroup t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_INST_NODE];ALL_TAC] THEN
  SUBGOAL_THEN `GSat S cval env(source_variableContext(source_posStackVariables ctx
    (source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))base))phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_NODE_CANDIDATE_STACK THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
   `source_posAnc t`;`source_posStackVariables ctx(source_posAnc t)base`;`source_keyLevels(source_posKey t)`;
   `source_keyArgs(source_posKey t)`;`source_posGroup t`;`cty:kexpr`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;
   `source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho`]
    SOURCE_POS_INSTANCE_CHECKED_CREST) THEN
  ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH;GSYM SOURCE_POS_STACK_VARIABLES_GROUP] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_KEY_CONTEXT_AT];
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_LFP_KEY_CONTEXT_AT;ALL_MEM];
      MP_TAC(SPECL[`ctx:source_nest_ctx`;`source_posAnc t`;`base:kexpr list`;
       `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`]
        SOURCE_POS_STACK_VARIABLES_GROUP) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_GROUP]]);;
let source_positivity_candidate_crest_theorems=["SOURCE_POS_NODE_CANDIDATE_CREST",SOURCE_POS_NODE_CANDIDATE_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CANDIDATE CREST VERIFIED] %s\n%!" name)source_positivity_candidate_crest_theorems;;
