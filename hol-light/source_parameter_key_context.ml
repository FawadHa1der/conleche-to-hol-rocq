(* A typed use of any member supplies the common retained source context.
   The cache invariant can therefore quantify over parameters independently
   of which member originally triggered the fresh group traversal. *)
open Con_leche;;
open Source_variable_key_context;;
open Source_retained_key_fit;;
open Source_retained_key_satisfaction;;
open Source_nested_variable_types;;
open Source_variable_type_context;;
let SOURCE_LFP_KEY_CONTEXT_AT = new_definition
 `source_lfpKeyContextAt S D env cval phi us ds hi vars rho <=>
   source_boundVariables vars /\ GSat S cval env(source_variableContext vars)phi rho /\
   ALL(\a. source_frame hi a /\ source_knownVariables vars a /\ GradedDenoted S cval env(source_readAt hi a)phi rho)ds /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    rho(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds) /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)`;;
let SOURCE_LFP_KEY_CONTEXT = new_definition
 `source_lfpKeyContext S D env cval phi us ds hi rel <=> ?vars. LENGTH vars=hi /\
   (!rho rho'. rel rho rho' ==> source_lfpKeyContextAt S D env cval phi us ds hi vars rho /\
     source_lfpKeyContextAt S D env cval phi us ds hi vars rho')`;;
let SOURCE_LFP_TYPED_KEY_CONTEXT_AT = prove
 (`!S D env cval ctx m n phi rho us ds indices hi k ni ty vars.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\ LENGTH vars=hi+k /\
   source_variableTypeAt S cval env phi rho vars(mkAppN(EConst n us)(APPEND ds indices)) ==>
   source_lfpKeyContextAt S D env cval phi us ds hi(source_take hi vars)(source_dropFrame k rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `vars:kexpr list`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`]
     SOURCE_VARIABLE_KEY_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];ASM_MESON_TAC[ALL_MEM];
    MATCH_MP_TAC SOURCE_LFP_RETAINED_KEY_FIT THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`m:num`;`n:kname`;`indices:kexpr list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_FRAMED];
    MATCH_MP_TAC SOURCE_LFP_RETAINED_KEY_SAT THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`m:num`;`n:kname`;`indices:kexpr list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_FRAMED]]);;
let SOURCE_LFP_TYPED_KEY_CONTEXT = prove
 (`!S D env cval ctx m n phi us ds indices hi k ni ty rel.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestedVariableTypes S cval env phi rel(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) ==>
   source_lfpKeyContext S D env cval phi us ds hi(source_dropRel k rel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestedVariableTypes S cval env phi rel(hi+k)(mkAppN(EConst n us)(APPEND ds indices))` THEN
  REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT] THEN EXISTS_TAC `source_take hi(vars:kexpr list)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_DROP_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
      `m:num`;`n:kname`;`phi:kname->num`;`rho:num->V`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`;
      `ni:num`;`ty:kexpr`;`vars:kexpr list`]SOURCE_LFP_TYPED_KEY_CONTEXT_AT) THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
      `m:num`;`n:kname`;`phi:kname->num`;`rho':num->V`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`;
      `ni:num`;`ty:kexpr`;`vars:kexpr list`]SOURCE_LFP_TYPED_KEY_CONTEXT_AT) THEN ASM_MESON_TAC[]]);;
let source_parameter_key_context_theorems=[
 "SOURCE_LFP_TYPED_KEY_CONTEXT_AT",SOURCE_LFP_TYPED_KEY_CONTEXT_AT;
 "SOURCE_LFP_TYPED_KEY_CONTEXT",SOURCE_LFP_TYPED_KEY_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARAMETER KEY CONTEXT VERIFIED] %s\n%!" name)source_parameter_key_context_theorems;;
