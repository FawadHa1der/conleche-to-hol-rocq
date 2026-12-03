(* Actual stack satisfaction and the executed N2 check type an inherited
   arbitrary hole at the true frozen telescope. Only the source prefix
   is projected; the candidate and true parameter frames are not equated. *)
open Con_leche;;
open Source_bound_variable_membership;;
open Source_nested_type_hole_independence;;
open Source_container_type_frames;;
open Source_stored_instance_type;;
open Source_nest_records;;
open Source_recursive_frame_access;;
open Source_candidate_hole_prefix;;
open Source_variable_context;;
open Source_block_telescope;;
open Source_syntax;;
let SOURCE_INHERITED_INSTANCE_HEAD_MEMBER = prove
 (`!S D env cval phi m name cv caps ctx hi us ds ni ty vars sigma reference k d xs candidate depth slot.
   source_lfpFormerEntry D env m name cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey name us ds)=INR(ni,ty) /\
   d=hi+k /\ LENGTH vars=d /\ source_boundVariables vars /\
   source_nthOption vars slot=SOME(EFVar slot ty) /\
   GSat S cval env(source_variableContext vars)phi sigma /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)d)sigma reference /\
   depth=d+LENGTH xs /\ candidate=source_consValues xs sigma ==>
   st_mem S(candidate(depth-1-slot))
    (interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))
     (Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k reference)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `slot<d` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption vars slot=SOME(EFVar slot ty)`) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN;ASSUME `LENGTH(vars:kexpr list)=d`] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame hi ty` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_FRAME THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`SourceNestKey name us ds`;`ni:num`] THEN
    REWRITE_TAC[SOURCE_KEYARGS] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(source_frame hi)ds`) THEN MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(sigma(d-1-slot))(interp S cval env(source_readAt d ty)phi sigma)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`sigma:num->V`;
     `vars:kexpr list`;`slot:num`;`ty:kexpr`]SOURCE_BOUND_VARIABLE_VALUE_MEMBER) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[ASSUME `LENGTH(vars:kexpr list)=d`]];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d ty)phi sigma=interp S cval env(source_readAt d ty)phi reference`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INSTANCE_READING_AGREEMENT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hi:num`;`SourceNestKey name us ds`;`ni:num`;`d:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ASSUME `source_frame hi ty`) THEN REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_RANGE];
      MP_TAC(ASSUME `source_frame hi ty`) THEN REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[];
      REWRITE_TAC[ASSUME `d=hi+k`;LE_ADD];REWRITE_TAC[LE_REFL]];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d ty)phi reference=
    interp S cval env(source_readAt hi ty)phi(source_dropFrame k reference)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `d=hi+k`] THEN MATCH_MP_TAC SOURCE_RETAINED_READING_DROP THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `m:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;
   `ds:kexpr list`;`ni:num`;`ty:kexpr`;`phi:kname->num`;`source_dropFrame k reference`]SOURCE_LFP_INSTANCE_TYPE_READING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(ASSUME `st_mem S(sigma(d-1-slot))(interp S cval env(source_readAt d ty)phi sigma)`) THEN
  REWRITE_TAC[ASSUME `interp S cval env(source_readAt d ty)phi sigma=interp S cval env(source_readAt d ty)phi reference`;
   ASSUME `interp S cval env(source_readAt d ty)phi reference=interp S cval env(source_readAt hi ty)phi(source_dropFrame k reference)`;
   ASSUME `interp S cval env(source_readAt hi ty)phi(source_dropFrame k reference)=
    interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))
     (Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k reference))`] THEN
  REWRITE_TAC[ASSUME `candidate=source_consValues xs sigma`;ASSUME `depth=d+LENGTH(xs:V list)`] THEN
  SIMP_TAC[ASSUME `slot<d`;SOURCE_HOLE_PREFIX_VALUE]);;
let source_inherited_instantiated_hole_head_theorems=["SOURCE_INHERITED_INSTANCE_HEAD_MEMBER",SOURCE_INHERITED_INSTANCE_HEAD_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INHERITED INSTANTIATED HOLE HEAD VERIFIED] %s\n%!" name)source_inherited_instantiated_hole_head_theorems;;
