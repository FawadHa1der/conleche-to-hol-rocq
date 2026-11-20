(* The named carrier is read at the actual truncated source key frame.
   Local index binders do not change retained key parameter values. *)
open Con_leche;;
open Source_stored_named_reading;;
open Source_stored_group_relation;;
open Source_recursive_frame_access;;
open Source_type_context;;
open Source_nat_reduction;;
let SOURCE_GROUP_KEY_FRAME_DROP = prove
 (`!S cval env phi hi k ds rho. ALL(source_frame hi)ds ==>
   source_consValues(MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)ds)(source_dropFrame(hi+k)rho)=
    source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_GROUP_KEY_FRAME] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)(ds:kexpr list)=
    MAP(\a. interp S cval env(source_readAt hi a)phi(source_dropFrame k rho))ds` SUBST1_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_RETAINED_READING_DROP THEN ASM_MESON_TAC[ALL_MEM];
    REWRITE_TAC[SOURCE_DROP_FRAME;ADD_ASSOC]]);;
let SOURCE_LFP_KEY_CARRIER_READING = prove
 (`!S D env cval m n cv caps phi rho us ds indices hi k.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH indices=LENGTH(source_lfpIndices D m) /\
   ALL(source_frame hi)ds /\ source_framedTypeAt S cval env phi rho(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) ==>
   source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)) /\
   st_mem S(source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)
     (MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)indices))
    (source_lfpIndexSpace S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho))m) /\
   interp S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho=
    st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)
       (MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)indices))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho /\
    ~(interp S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho=st_pt S)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_GRADEDTY;ST_ISTY_NE_PT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `phi:kname->num`;`rho:num->V`;`us:klevel list`;`MAP(source_readAt(hi+k))(ds:kexpr list)`;
   `MAP(source_readAt(hi+k))(indices:kexpr list)`;`source_dropFrame(hi+k)rho`]SOURCE_LFP_NAMED_CARRIER_READING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;MAP_APPEND]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM MAP_o;o_DEF] THEN ASM_SIMP_TAC[SOURCE_GROUP_KEY_FRAME_DROP] THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;MAP_APPEND;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF]] THEN MESON_TAC[]);;
let source_stored_key_reading_theorems=[
 "SOURCE_GROUP_KEY_FRAME_DROP",SOURCE_GROUP_KEY_FRAME_DROP;
 "SOURCE_LFP_KEY_CARRIER_READING",SOURCE_LFP_KEY_CARRIER_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED KEY READING VERIFIED] %s\n%!" name)source_stored_key_reading_theorems;;
