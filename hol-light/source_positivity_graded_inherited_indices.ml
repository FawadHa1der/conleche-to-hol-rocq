(* Inherited arbitrary values get their true frozen domains from actual
   stack satisfaction and N2. The executed leaf arity then yields a full
   index fit without assuming a callee fit or prior IH inhabitants. *)
open Con_leche;;
open Source_inherited_instantiated_hole_head;;
open Source_graded_hole_index_fit;;
open Source_positivity_graded_root_indices;;
open Source_stored_group_selection;;
open Source_type_context;;
open Source_hole_values;;
open Source_nest_records;;
let SOURCE_POS_GRADED_INHERITED_INDICES = prove
 (`!S D env cval phi m name cv caps ctx hi us ds ni ty vars sigma reference k d xs candidate depth slot
   stack roots leaf leafTy holeBase values.
   SetTheory S /\ source_lfpFormerSyntax D env /\ MEM name(source_lfpNames D) /\ m=source_lfpMember D name /\
   source_lfpFormerEntry D env m name cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey name us ds)=INR(ni,ty) /\
   d=hi+k /\ LENGTH vars=d /\ source_boundVariables vars /\
   source_nthOption vars slot=SOME(EFVar slot ty) /\
   GSat S cval env(source_variableContext vars)phi sigma /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)d)sigma reference /\
   depth=d+LENGTH xs /\ candidate=source_consValues xs sigma /\
   source_nestHoleAt ctx stack slot=SOME(SourceNestHole(SourceNestKey name us ds)holeBase) /\
   getAppFn leaf=EFVar slot leafTy /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_framedTypeAt S cval env phi candidate depth leaf /\
   values=MAP(\a. interp S cval env(source_readAt depth a)phi candidate)(getAppArgs leaf) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    (source_groupKeyFrame S cval env phi hi ds(source_dropFrame k reference))(source_lfpIndices D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_INHERITED_INSTANCE_HEAD_MEMBER)))SOURCE_INHERITED_INSTANCE_HEAD_MEMBER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`leaf:kexpr`;`roots:source_pos_tree list`;`slot:num`;
   `leafTy:kexpr`;`SourceNestHole(SourceNestKey name us ds)holeBase`]SOURCE_POS_HOLE_LEAF_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYARGS] THEN DISCH_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`name:kname`]SOURCE_LFP_MEMBER_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(source_lfpIndices D m)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `values=MAP(\a. interp S cval env(source_readAt depth a)phi candidate)(getAppArgs leaf)`;LENGTH_MAP;
     ASSUME `m=source_lfpMember D name`] THEN
    MP_TAC(ASSUME `LENGTH(getAppArgs leaf)+LENGTH(ds:kexpr list)=source_nestArity ctx name`) THEN
    REWRITE_TAC[ASSUME `LENGTH(ds:kexpr list)=LENGTH(source_lfpParams D)`;
     ASSUME `source_nestArity ctx name=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D name))`] THEN
    MESON_TAC[ADD_SYM;EQ_ADD_RCANCEL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`candidate:num->V`;
   `depth:num`;`leaf:kexpr`]SOURCE_FRAMED_TYPE_AT_GRADE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_GRADED_HOLE_TELESCOPE_FIT THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`depth:num`;`leaf:kexpr`;
   `slot:num`;`leafTy:kexpr`;`candidate:num->V`;
   `\rho:num->V. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(ESort(source_formerSort cv))
    (Level_substFn phi(cv_lparams cv)us)rho`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[SOURCE_PI_FIELDS_READING] THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_graded_inherited_indices_theorems=["SOURCE_POS_GRADED_INHERITED_INDICES",SOURCE_POS_GRADED_INHERITED_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GRADED INHERITED INDICES VERIFIED] %s\n%!" name)source_positivity_graded_inherited_indices_theorems;;
