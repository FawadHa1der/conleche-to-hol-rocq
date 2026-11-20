(* Local constructor indices may remain at the current field depth: only
   the actual common parameters are transported to the retained key frame. *)
open Con_leche;;
open Source_stored_parameter_fits;;
open Source_stored_group_context;;
open Source_recursive_frame_access;;
open Source_type_context;;
let SOURCE_LFP_RETAINED_KEY_FIT = prove
 (`!S D env cval ctx m n phi rho us ds indices hi k ni ty.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_framedTypeAt S cval env phi rho(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_lfpLparams D)us)(source_dropFrame k rho)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt hi a)phi(source_dropFrame k rho))ds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(cv_lparams cv)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
      `cv:constant_val`;`caps:ind_caps`;`ni:num`;`ty:kexpr`]SOURCE_NEST_INDEX_INSTANCE) THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho /\
    ~(interp S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho=st_pt S)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_GRADEDTY;ST_ISTY_NE_PT];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)(ds:kexpr list)=
    MAP(\a. interp S cval env(source_readAt hi a)phi(source_dropFrame k rho))ds` ASSUME_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RETAINED_READING_DROP THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;
    `us:klevel list`;`MAP(source_readAt(hi+k))(ds:kexpr list)`;`MAP(source_readAt(hi+k))(indices:kexpr list)`;
    `source_dropFrame k rho`]SOURCE_LFP_NAMED_COMMON_FIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;MAP_APPEND]) THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];
    ASM_REWRITE_TAC[GSYM MAP_o;o_DEF]]);;
let source_retained_key_fit_theorems=["SOURCE_LFP_RETAINED_KEY_FIT",SOURCE_LFP_RETAINED_KEY_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED KEY FIT VERIFIED] %s\n%!" name)source_retained_key_fit_theorems;;
