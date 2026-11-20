(* Each source-ordered mutual hole has its actual instantiated annotation,
   its graded type, and the value supplied by a typed stored tuple. *)
open Con_leche;;
open Source_stored_instance_grading;;
open Source_stored_group_hole_typing;;
open Source_container_group_indices;;
open Source_container_type_frames;;
let SOURCE_ALL2_SAME_MAP = prove
 (`!xs:A list. !P:B->C->bool. !f:A->B. !g:A->C.
   (!x. MEM x xs ==> P(f x)(g x)) ==> ALL2 P(MAP f xs)(MAP g xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM;MAP;ALL2] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];FIRST_X_ASSUM(MP_TAC o SPECL[`P:B->C->bool`;`f:A->B`;`g:A->C`]) THEN ASM_MESON_TAC[]]);;
let SOURCE_LFP_GROUP_ANNOTATIONS = prove
 (`!S D env cval ctx hi us ds n ni ty names grp phi rho X.
   SetTheory S /\ GradedEnvModel S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   ALL(\a. GradedDenoted S cval env(source_readAt hi a)phi rho)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    rho(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==>
   ALL2(\A x. source_frame hi A /\ source_gradedTy S cval env phi rho(source_readAt hi A) /\
     st_mem S x(interp S cval env(source_readAt hi A)phi rho))(MAP SND grp)
    (source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p:kname#kexpr. MEM p grp ==>
    ?nj. source_nestInstType ctx hi(SourceNestKey(FST p)us ds)=INR(nj,SND p)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_INSTANCES THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`[(n:kname,ty:kexpr)]`] THEN
    ASM_REWRITE_TAC[MEM] THEN X_GEN_TAC `p:kname#kexpr` THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ni:num` THEN ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_frame hi)ds` THEN MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_GROUP_VALUES] THEN MATCH_MP_TAC SOURCE_ALL2_SAME_MAP THEN BETA_TAC THEN
  X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D(FST(p:kname#kexpr)))=SOME(FST p) /\
    source_lfpMember D(FST p)<source_lfpWidth D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env(source_lfpMember D(FST(p:kname#kexpr)))(FST p)cv caps /\
    cv_lparams cv=source_lfpLparams D`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `?nj. source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(nj,SND p)`
    (X_CHOOSE_TAC `nj:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_FRAME THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`SourceNestKey(FST(p:kname#kexpr))us ds`;`nj:num`] THEN
    ASM_REWRITE_TAC[SOURCE_KEYARGS];
    MATCH_MP_TAC SOURCE_LFP_INSTANCE_GRADED_TYPE THEN
    MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`source_lfpMember D(FST(p:kname#kexpr))`;`FST(p:kname#kexpr)`;
      `cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;`us:klevel list`;`ds:kexpr list`;`nj:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
      `source_lfpMember D(FST(p:kname#kexpr))`;`FST(p:kname#kexpr)`;`cv:constant_val`;`caps:ind_caps`;
      `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`nj:num`;`SND(p:kname#kexpr)`;
      `phi:kname->num`;`rho:num->V`;`X:num->V`]SOURCE_LFP_INSTANCE_HOLE_MEMBER) THEN ASM_REWRITE_TAC[]]);;
let source_stored_group_annotations_theorems=[
 "SOURCE_ALL2_SAME_MAP",SOURCE_ALL2_SAME_MAP;
 "SOURCE_LFP_GROUP_ANNOTATIONS",SOURCE_LFP_GROUP_ANNOTATIONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP ANNOTATIONS VERIFIED] %s\n%!" name)source_stored_group_annotations_theorems;;
