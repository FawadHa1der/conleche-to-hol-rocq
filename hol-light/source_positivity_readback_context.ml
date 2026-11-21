(* A node's actual restored named-hole valuation satisfies its canonical
   extended stack. The premise is the checked ancestor prefix fit. *)
open Con_leche;;
open Source_positivity_candidate_stack;;
open Source_positivity_tree;;
open Source_positivity_stack_variables;;
open Source_parameter_key_context;;
open Source_fitted_readback_frame;;
open Source_partial_reading;;
let SOURCE_POS_READBACK = new_definition
 `source_posReadback S cval env phi ctx prog dt target=
   source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)(source_hiAt ctx(LENGTH prog))dt target`;;
let SOURCE_POS_GROUP_STACK_HI = prove
 (`!ctx prog us ds grp. source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds grp))=
   source_hiAt ctx(LENGTH prog)+LENGTH grp`,
  REWRITE_TAC[SOURCE_POS_GROUP_STACK;LENGTH_APPEND;LENGTH_REVERSE;LENGTH_MAP;SOURCE_HI_AT] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM);;
let SOURCE_POS_NODE_READBACK_CONTEXT = prove
 (`!S D env cval phi r ctx base t dt target.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup t)) ==> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_nestStackClosed(source_posAnc t) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
    (source_posReadback S cval env phi ctx(source_posAnc t)dt target) ==>
   GSat S cval env(source_variableContext(source_posStackVariables ctx
    (source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))base))phi
    (source_posReadback S cval env phi ctx
     (source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
    (source_posReadback S cval env phi ctx(source_posAnc t)dt target)`) THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT;SOURCE_POS_READBACK] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`source_posAnc t`;`source_hiAt ctx(LENGTH(source_posAnc t))`;`dt:num`;`target:num->V`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`]
    SOURCE_LFP_FITTED_READBACK_FRAME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_POS_GROUP_STACK] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_POS_READBACK;SOURCE_POS_GROUP_STACK_HI] THEN
  MATCH_MP_TAC SOURCE_POS_NODE_TRUE_STACK THEN EXISTS_TAC `r:source_calls` THEN
  ASM_REWRITE_TAC[GSYM SOURCE_POS_READBACK]);;
let source_positivity_readback_context_theorems=[
 "SOURCE_POS_GROUP_STACK_HI",SOURCE_POS_GROUP_STACK_HI;
 "SOURCE_POS_NODE_READBACK_CONTEXT",SOURCE_POS_NODE_READBACK_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY READBACK CONTEXT VERIFIED] %s\n%!" name)source_positivity_readback_context_theorems;;
