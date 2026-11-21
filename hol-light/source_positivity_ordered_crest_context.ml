(* Every ordered candidate pair for an actual node shares its canonical
   source binding list. Checked crests therefore retain the variable
   provenance needed by nested named-container parameter prefixes. *)
open Con_leche;;
open Source_positivity_candidate_crest;;
open Source_stored_group_monotone_relation;;
open Source_nested_variable_types;;
open Source_positivity_stack_variables;;
open Source_positivity_tree;;
open Source_container_hole_frames;;
let SOURCE_POS_ORDERED_CREST_CONTEXT = prove
 (`!S D env cval phi r ctx base t rel cty crest ty u.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup t)) ==> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   (!rho rho'. rel rho rho' ==>
    source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho /\
    source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho') /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST(source_posGroup t))(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(source_posAnc t))+i)(SND p))(source_posGroup t))cty=SOME crest /\
   source_call_infer r env(source_hiAt ctx(LENGTH(source_posAnc t))+LENGTH(source_posGroup t))crest=INR ty /\
   source_ensureSort r env(source_hiAt ctx(LENGTH(source_posAnc t))+LENGTH(source_posGroup t))ty=INR u ==>
   source_nestedVariableTypes S cval env phi
    (source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_posGroup t)(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t)))rel)
    (source_hiAt ctx(LENGTH(source_posAnc t))+LENGTH(source_posGroup t))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN
  EXISTS_TAC `source_posStackVariables ctx(source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))
    (source_keyArgs(source_posKey t))(source_posGroup t))base` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH] THEN
    REWRITE_TAC[SOURCE_POS_GROUP_STACK;LENGTH_APPEND;LENGTH_REVERSE;LENGTH_MAP;SOURCE_HI_AT;ADD_ASSOC] THEN
    MESON_TAC[ADD_ASSOC;ADD_SYM];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_LFP_GROUP_MONO_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V`
   (X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)))) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SOURCE_POS_NODE_CANDIDATE_CREST THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`cty:kexpr`;`ty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_positivity_ordered_crest_context_theorems=["SOURCE_POS_ORDERED_CREST_CONTEXT",SOURCE_POS_ORDERED_CREST_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ORDERED CREST CONTEXT VERIFIED] %s\n%!" name)source_positivity_ordered_crest_context_theorems;;
