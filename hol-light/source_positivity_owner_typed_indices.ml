(* The actual ancestor owner selects its instantiated stack annotation.
   Satisfaction, N2, and the exact readback prefix derive the frozen
   index fit of the executed candidate leaf. *)
open Con_leche;;
open Source_positivity_graded_inherited_indices;;
open Source_positivity_owner_prefix_readback;;
open Source_positivity_owner_hole;;
open Source_positivity_owner_frame;;
open Source_positivity_stack_hole_typing;;
open Source_positivity_stack_variables;;
open Source_positivity_group_instances;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_readback_context;;
open Source_positivity_tree;;
open Source_parameter_key_context;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_nest_records;;
open Source_type_context;;
open Source_hole_spines;;
let source_owner_typed_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_POS_OWNER_TYPED_INDICES = prove
 (`!S D env cval phi m name cv caps ctx forest rows caller owner node callerProg ownerProg ls ds hi reference vars
   base sigma dt target i h xs candidate depth stack leaf leafTy leafRoots values.
   SetTheory S /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpFormerRecord S D env cval /\ MEM name(source_lfpNames D) /\ m=source_lfpMember D name /\
   source_lfpFormerEntry D env m name cv caps /\ source_nthOption(source_lfpNames D)m=SOME name /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   node=source_posIndexedNode rows owner /\ callerProg=source_posAnc(source_posIndexedNode rows caller) /\
   ownerProg=source_posAnc node /\ ls=source_keyLevels(source_posKey node) /\ ds=source_keyArgs(source_posKey node) /\
   hi=source_hiAt ctx(LENGTH ownerProg) /\ reference=source_posReadback S cval env phi ctx ownerProg dt target /\
   source_lfpKeyContextAt S D env cval phi ls ds hi vars reference /\ source_posInstNode ctx node /\
   source_posOwnerOrigin forest ctx rows caller i owner /\ source_nthOption(REVERSE callerProg)i=SOME h /\
   name=source_keyName(source_holeKey h) /\ LENGTH base=source_hiAt ctx 0 /\
   source_boundVariables(source_posStackVariables ctx callerProg base) /\
   GSat S cval env(source_variableContext(source_posStackVariables ctx callerProg base))phi sigma /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH callerProg))(source_ctxNumParams ctx)
     (source_hiAt ctx(LENGTH callerProg)))sigma(source_posReadback S cval env phi ctx callerProg dt target) /\
   depth=source_hiAt ctx(LENGTH callerProg)+LENGTH xs /\ candidate=source_consValues xs sigma /\
   source_nestHoleAt ctx stack(source_hiAt ctx 0+i)=SOME h /\
   getAppFn leaf=EFVar(source_hiAt ctx 0+i)leafTy /\ source_posFieldLeaf ctx stack leaf leafRoots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_framedTypeAt S cval env phi candidate depth leaf /\
   values=MAP(\a. interp S cval env(source_readAt depth a)phi candidate)(getAppArgs leaf) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    (source_groupKeyFrame S cval env phi hi ds reference)(source_lfpIndices D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`forest:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `caller:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_DATA) THEN
  REWRITE_TAC[GSYM(ASSUME `callerProg=source_posAnc(source_posIndexedNode rows caller)`);
   GSYM(ASSUME `(node:source_pos_tree)=source_posIndexedNode rows owner`);
   GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);
   GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`)] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `q:kname#kexpr` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `name=FST(q:kname#kexpr)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `name=source_keyName(source_holeKey h)`;
     ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))ls ds)hi`;SOURCE_HOLEKEY;SOURCE_KEYNAME];ALL_TAC] THEN
  SUBGOAL_THEN `?ni. source_nestInstType ctx hi(SourceNestKey name ls ds)=INR(ni,SND(q:kname#kexpr))`
    (X_CHOOSE_TAC `ni:num`) THENL
   [MP_TAC(ASSUME `source_posInstNode ctx node`) THEN
    REWRITE_TAC[SOURCE_POS_INST_NODE;SOURCE_POS_GROUP_INSTANCES] THEN
    DISCH_THEN(MP_TAC o SPEC `q:kname#kexpr`) THEN
    REWRITE_TAC[GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);
     GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`);
     GSYM(ASSUME `name=FST(q:kname#kexpr)`)] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_posHoleType ctx h=SND(q:kname#kexpr)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))ls ds)hi`;
     GSYM(ASSUME `name=FST(q:kname#kexpr)`)] THEN
    MATCH_MP_TAC SOURCE_POS_HOLE_TYPE_CHECKED THEN MAP_EVERY EXISTS_TAC[`hi:num`;`ni:num`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`callerProg:source_nest_hole list`;`base:kexpr list`;`i:num`;`h:source_nest_hole`]
   SOURCE_POS_STACK_HOLE_BINDING) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `source_posHoleType ctx h=SND(q:kname#kexpr)`] THEN DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `forest:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`caller:num`;`i:num`;`owner:num`;`dt:num`;`target:num->V`]
   SOURCE_POS_OWNER_READBACK_PREFIX) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `callerProg=source_posAnc(source_posIndexedNode rows caller)`);
   GSYM(ASSUME `(node:source_pos_tree)=source_posIndexedNode rows owner`);
   GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`);
   GSYM(ASSUME `reference=source_posReadback S cval env phi ctx ownerProg dt target`)] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpFormerSyntax D env /\ source_lfpLevelParams D env` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecord S D env cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_LFP_FORMER_ENTRY](ASSUME `source_lfpFormerEntry D env m name cv caps`))) THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`]
   SOURCE_LFP_LEVEL_PARAMS_LOOKUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH(ds:kexpr list)=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi ls ds hi vars reference`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[SOURCE_SPINE_FIT_LENGTH;LENGTH_MAP;ALL_MEM];ALL_TAC] THEN
  MP_TAC(source_owner_typed_spec SOURCE_POS_GRADED_INHERITED_INDICES
   ["us",`ls:klevel list`;"ty",`SND(q:kname#kexpr)`;"vars",`source_posStackVariables ctx callerProg base`;
    "reference",`source_posReadback S cval env phi ctx callerProg dt target`;
    "d",`source_hiAt ctx(LENGTH(callerProg:source_nest_hole list))`;"slot",`source_hiAt ctx 0+i`;
    "roots",`leafRoots:source_pos_tree list`;"holeBase",`hi:num`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC SOURCE_POS_STACK_VARIABLES_LENGTH THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM(ASSUME `name=FST(q:kname#kexpr)`)] THEN
      FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))ls ds)hi`;
       GSYM(ASSUME `name=FST(q:kname#kexpr)`)]th))];
    REWRITE_TAC[ASSUME `cv_lparams cv=source_lfpLparams D`;
     ASSUME `source_dropFrame k(source_posReadback S cval env phi ctx callerProg dt target)=reference`] THEN
    DISCH_THEN ACCEPT_TAC]);;
let source_positivity_owner_typed_indices_theorems=["SOURCE_POS_OWNER_TYPED_INDICES",SOURCE_POS_OWNER_TYPED_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER TYPED INDICES VERIFIED] %s\n%!" name)source_positivity_owner_typed_indices_theorems;;
