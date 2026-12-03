(* The current group's actual slot and source arity select the candidate
   hole family. The graded leaf derives its frozen index fit directly. *)
open Con_leche;;
open Source_graded_hole_index_fit;;
open Source_positivity_graded_root_indices;;
open Source_positivity_hole_members;;
open Source_stored_group_values;;
open Source_stored_group_selection;;
open Source_candidate_hole_prefix;;
open Source_type_context;;
open Source_nest_records;;
open Source_block_telescope;;
open Source_ctor_return;;
open Source_member_holes;;
let SOURCE_POS_GRADED_GROUP_INDICES = prove
 (`!S cval env phi D levels ctx params X grp sigma xs j q hi slot d candidate leaf ty values stack roots holeBase us ds.
   SetTheory S /\ source_lfpFormerSyntax D env /\ source_ctxFind ctx=Env_find env /\
   source_nthOption grp j=SOME q /\ MEM(FST q)(source_lfpNames D) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   source_nestHoleAt ctx stack slot=SOME(SourceNestHole(SourceNestKey(FST q)us ds)holeBase) /\
   slot=hi+j /\ d=hi+LENGTH grp+LENGTH xs /\
   candidate=source_consValues xs(source_consValues(source_lfpGroupValues S D levels params X grp)sigma) /\
   getAppFn leaf=EFVar slot ty /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_framedTypeAt S cval env phi candidate d leaf /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels params
    (source_lfpIndices D(source_lfpMember D(FST q)))values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(grp:(kname#kexpr)list) /\ hi+j<hi+LENGTH grp` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption(grp:(kname#kexpr)list)j=SOME q`) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LT_ADD_LCANCEL] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `candidate(d-1-slot)=source_lfpHole S D levels params X(source_lfpMember D(FST(q:kname#kexpr)))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `candidate=source_consValues xs(source_consValues(source_lfpGroupValues S D levels params X grp)sigma)`;
     ASSUME `d=hi+LENGTH(grp:(kname#kexpr)list)+LENGTH(xs:V list)`;ASSUME `slot=hi+j`] THEN
    ASM_SIMP_TAC[SOURCE_HOLE_PREFIX_VALUE;SOURCE_BLOCK_HOLE_INDEX] THEN
    MATCH_MP_TAC SOURCE_LFP_GROUP_VALUE_AT THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`leaf:kexpr`;`roots:source_pos_tree list`;`slot:num`;
   `ty:kexpr`;`SourceNestHole(SourceNestKey(FST(q:kname#kexpr))us ds)holeBase`]SOURCE_POS_HOLE_LEAF_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYARGS] THEN DISCH_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`FST(q:kname#kexpr)`]SOURCE_LFP_MEMBER_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(source_lfpIndices D(source_lfpMember D(FST(q:kname#kexpr))))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf)`;LENGTH_MAP] THEN
    MP_TAC(ASSUME `LENGTH(getAppArgs leaf)+LENGTH(ds:kexpr list)=source_nestArity ctx(FST(q:kname#kexpr))`) THEN
    REWRITE_TAC[ASSUME `LENGTH(ds:kexpr list)=LENGTH(source_lfpParams D)`;
     ASSUME `source_nestArity ctx(FST(q:kname#kexpr))=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D(FST q)))`] THEN
    MESON_TAC[ADD_SYM;EQ_ADD_RCANCEL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`candidate:num->V`;
   `d:num`;`leaf:kexpr`]SOURCE_FRAMED_TYPE_AT_GRADE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_GRADED_HOLE_FAMILY_FIT THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`leaf:kexpr`;
   `slot:num`;`ty:kexpr`;`candidate:num->V`;
   `\vs:V list. st_app S(X(source_lfpMember D(FST(q:kname#kexpr))))
    (source_tupW S(source_lfpIndexLevel D levels(source_lfpMember D(FST q)))vs)`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[ASSUME `candidate(d-1-slot)=source_lfpHole S D levels params X(source_lfpMember D(FST(q:kname#kexpr)))`;
   SOURCE_LFP_HOLE]);;
let source_positivity_graded_group_indices_theorems=["SOURCE_POS_GRADED_GROUP_INDICES",SOURCE_POS_GRADED_GROUP_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GRADED GROUP INDICES VERIFIED] %s\n%!" name)source_positivity_graded_group_indices_theorems;;
