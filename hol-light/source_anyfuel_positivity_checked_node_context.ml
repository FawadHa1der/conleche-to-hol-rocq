(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_checked_key_context;;
open Source_positivity_binding_goal;;
open Source_positivity_checked_node_key;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_node_parameter_count;;
open Source_positivity_stack_variables;;
open Source_stored_group_selection;;

let SOURCE_ANYFUEL_POS_NODE_CHECKED_CONTEXT = prove
 (`!S D env cval phi mode anyFuel ctx base t rho.
   GradedEnvModel S env cval /\ (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
   source_posNodeFrame(source_pureKnot mode anyFuel)env ctx t /\ source_posInstNode ctx t /\
   source_posNodeBindings ctx base t /\ source_posContainerKey ctx t /\
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi rho ==>
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_keyName(source_posKey t))(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_NODE_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_keyArgs(source_posKey t))=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_NODE_PARAMETER_COUNT THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_NODE_CHECKED_KEY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `ni:num`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `out:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED];ALL_TAC] THEN
  UNDISCH_TAC `source_posNodeBindings ctx base t` THEN REWRITE_TAC[SOURCE_POS_NODE_BINDINGS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `ctx:source_nest_ctx`;`source_lfpMember D n`;`n:kname`;`phi:kname->num`;`rho:num->V`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`ni:num`;`ty:kexpr`;
   `source_posStackVariables ctx(source_posAnc t)base`;`mode:source_mode`;`anyFuel:num`;`out:kexpr`]
    SOURCE_LFP_CHECKED_KEY_CONTEXT) THEN
  ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH]);;
let source_anyfuel_positivity_checked_node_context_theorems=[
 "SOURCE_ANYFUEL_POS_NODE_CHECKED_CONTEXT",SOURCE_ANYFUEL_POS_NODE_CHECKED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_checked_node_context_theorems;;
