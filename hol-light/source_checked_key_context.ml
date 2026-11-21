(* The K.52 checker run constructs the full stored key context from its
   actual source variable bindings, including all argument gradings. *)
open Con_leche;;
open Source_variable_checked_spine;;
open Source_inferred_spine_execution;;
open Source_inferred_key_parameters;;
open Source_parameter_key_context;;
let SOURCE_LFP_CHECKED_KEY_CONTEXT = prove
 (`!S D env cval ctx m n phi rho us ds ni ty vars mode fuel out.
   GradedEnvModel S env cval /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ source_boundVariables vars /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)ds /\
   GSat S cval env(source_variableContext vars)phi rho /\
   source_nestInstType ctx(LENGTH vars)(SourceNestKey n us ds)=INR(ni,ty) /\
   source_call_infer(source_pureKnot mode fuel)env(LENGTH vars)(mkAppN(EConst n us)ds)=INR out ==>
   source_lfpKeyContextAt S D env cval phi us ds(LENGTH vars)vars rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(cv_lparams cv) /\
    source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`LENGTH(vars:kexpr list)`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
      `cv:constant_val`;`caps:ind_caps`;`ni:num`;`ty:kexpr`]SOURCE_NEST_INDEX_INSTANCE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_iotaGood S cval env phi(LENGTH(vars:kexpr list))(source_variableContext vars)rho)ds`
   ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_VARIABLE_BOUND_IOTA THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineInferred mode env(LENGTH(vars:kexpr list))(mkAppN(EConst n us)ds)out`
   ASSUME_TAC THENL [REWRITE_TAC[SOURCE_SPINE_INFERRED] THEN EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt(LENGTH(vars:kexpr list))a)phi rho)ds`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_VARIABLE_CHECKED_ARGUMENTS THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`n:kname`;`us:klevel list`;`out:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `mode:source_mode`;`LENGTH(vars:kexpr list)`;`source_variableContext vars`;`rho:num->V`;`rho:num->V`;
      `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`us:klevel list`;`ds:kexpr list`;`out:kexpr`;`ty:kexpr`]
      SOURCE_LFP_INFERRED_PARAMETER_FIT) THEN ASM_REWRITE_TAC[SOURCE_VARIABLE_CONTEXT_LENGTH] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];
    REWRITE_TAC[SOURCE_GROUP_KEY_FRAME] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `mode:source_mode`;`LENGTH(vars:kexpr list)`;`source_variableContext vars`;`rho:num->V`;`source_dropFrame(LENGTH(vars:kexpr list))rho`;
      `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`us:klevel list`;`ds:kexpr list`;`out:kexpr`;`ty:kexpr`]
      SOURCE_LFP_INFERRED_PARAMETER_SAT) THEN ASM_REWRITE_TAC[SOURCE_VARIABLE_CONTEXT_LENGTH] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]]);;
let source_checked_key_context_theorems=["SOURCE_LFP_CHECKED_KEY_CONTEXT",SOURCE_LFP_CHECKED_KEY_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED KEY CONTEXT VERIFIED] %s\n%!" name)source_checked_key_context_theorems;;
