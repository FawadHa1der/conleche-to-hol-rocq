(* Every recorded owner instance has the block's actual checked sort.
   The equality comes from its executed nestInstType universe comparison. *)
open Con_leche;;
open Source_positivity_node_group_run;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_derivation;;
open Source_parameter_key_context;;
open Source_container_instance_sort;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
let SOURCE_POS_NODE_SORT = prove
 (`!S D env cval phi r ctx t vars rho.
   source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))vars rho ==>
   source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))=
    Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_NODE_GROUP_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
    source_lfpFormerSyntax D env /\ source_lfpLevelParams D env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env(source_lfpMember D n)n cv caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_LEVEL_PARAMS_LOOKUP;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_keyArgs(source_posKey t))=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_hiAt ctx(LENGTH(source_posAnc t)))vars rho`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[SOURCE_SPINE_FIT_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`source_lfpMember D n`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `ctx:source_nest_ctx`;`env:kenv`;`source_hiAt ctx(LENGTH(source_posAnc t))`;`source_keyLevels(source_posKey t)`;
   `source_keyArgs(source_posKey t)`;`ni:num`;`ty:kexpr`]SOURCE_LFP_INSTANCE_SORT) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_positivity_node_sort_theorems=["SOURCE_POS_NODE_SORT",SOURCE_POS_NODE_SORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE SORT VERIFIED] %s\n%!" name)source_positivity_node_sort_theorems;;
