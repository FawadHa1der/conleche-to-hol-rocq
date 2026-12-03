(* The actual normalized named leaf selects its installed carrier at
   the retained key frame; its checked type supplies the complete fit. *)
open Con_leche;;
open Source_stored_key_reading;;
open Source_former_parameters;;
let SOURCE_NAMED_LEAF_CARRIER = prove
 (`!S D env cval m n cv caps phi candidate us leaf np hi k.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ np=LENGTH(source_lfpParams D) /\
   getAppFn leaf=EConst n us /\ LENGTH(getAppArgs leaf)=np+LENGTH(source_lfpIndices D m) /\
   ALL(source_frame hi)(source_take np(getAppArgs leaf)) /\
   source_framedTypeAt S cval env phi candidate(hi+k)leaf ==>
   source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)
    (source_groupKeyFrame S cval env phi hi(source_take np(getAppArgs leaf))(source_dropFrame k candidate)) /\
   st_mem S(source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)
     (MAP(\a. interp S cval env(source_readAt(hi+k)a)phi candidate)(source_drop np(getAppArgs leaf))))
    (source_lfpIndexSpace S D(Level_substFn phi(cv_lparams cv)us)
      (source_groupKeyFrame S cval env phi hi(source_take np(getAppArgs leaf))(source_dropFrame k candidate))m) /\
   interp S cval env(source_readAt(hi+k)leaf)phi candidate=
    st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)
      (source_groupKeyFrame S cval env phi hi(source_take np(getAppArgs leaf))(source_dropFrame k candidate))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)
       (MAP(\a. interp S cval env(source_readAt(hi+k)a)phi candidate)(source_drop np(getAppArgs leaf))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `mkAppN(EConst n us)(APPEND(source_take np(getAppArgs leaf))(source_drop np(getAppArgs leaf)))=leaf` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_TAKE_DROP] THEN ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`candidate:num->V`;`us:klevel list`;
   `source_take np(getAppArgs leaf)`;`source_drop np(getAppArgs leaf)`;`hi:num`;`k:num`]SOURCE_LFP_KEY_CARRIER_READING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL[`getAppArgs leaf`;`np:num`]SOURCE_TAKE_LENGTH_EQ) THEN ASM_REWRITE_TAC[LE_ADD];
      ASM_REWRITE_TAC[SOURCE_DROP_LENGTH;ADD_SUB2]];
    ASM_REWRITE_TAC[]]);;
let source_named_leaf_carrier_theorems=["SOURCE_NAMED_LEAF_CARRIER",SOURCE_NAMED_LEAF_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED LEAF CARRIER VERIFIED] %s\n%!" name)source_named_leaf_carrier_theorems;;
