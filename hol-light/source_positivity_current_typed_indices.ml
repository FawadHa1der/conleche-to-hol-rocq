(* The actual current-group slot chooses its candidate family. The graded
   leaf supplies its index fit, transported by the executed N2 agreement. *)
open Con_leche;;
open Source_positivity_graded_group_indices;;
open Source_positivity_group_holes;;
open Source_positivity_owner_typed_indices;;
open Source_container_index_agreement;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
open Source_nest_records;;
open Source_block_shape;;
open Source_block_telescope;;
let SOURCE_POS_CURRENT_TYPED_INDICES = prove
 (`!S cval env phi D levels ctx params trueFrame X prog us ds grp sigma xs slot h d candidate leaf ty values stack roots m.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   stack=source_posGroupStack ctx prog us ds grp /\ source_nestHoleAt ctx stack slot=SOME h /\
   ~(slot<source_hiAt ctx(LENGTH prog)) /\ m=source_lfpMember D(source_keyName(source_holeKey h)) /\
   (!k. k<source_lfpWidth D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels
     params trueFrame(source_lfpIndices D k)) /\
   d=source_hiAt ctx(LENGTH prog)+LENGTH grp+LENGTH xs /\
   candidate=source_consValues xs(source_consValues(source_lfpGroupValues S D levels params X grp)sigma) /\
   getAppFn leaf=EFVar slot ty /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_framedTypeAt S cval env phi candidate d leaf /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels trueFrame(source_lfpIndices D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH prog))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~(slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`) THEN MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `?q:kname#kexpr. source_nthOption grp(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=SOME q /\
   h=SourceNestHole(SourceNestKey(FST q)us ds)(source_hiAt ctx(LENGTH prog))`
   (X_CHOOSE_THEN `q:kname#kexpr` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ASSUME `source_nestHoleAt ctx stack slot=SOME h`) THEN
    REWRITE_TAC[ASSUME `stack=source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`] THEN
    GEN_REWRITE_TAC(LAND_CONV o LAND_CONV o RAND_CONV)
     [ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH prog))`] THEN
    REWRITE_TAC[SOURCE_POS_GROUP_NEW_HOLE;SOURCE_OPTION_MAP_SOME];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(FST(q:kname#kexpr))(source_lfpNames D)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `q:kname#kexpr` THEN
    REWRITE_TAC[] THEN MP_TAC(ASSUME `source_nthOption(grp:(kname#kexpr)list)(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=SOME q`) THEN
    MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `m=source_lfpMember D(FST(q:kname#kexpr))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `m=source_lfpMember D(source_keyName(source_holeKey h))`;
     ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`;
     SOURCE_HOLEKEY;SOURCE_KEYNAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerSyntax D env /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecord S D env cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `m<source_lfpWidth D` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpWidth D=source_lfpMembers D`;ASSUME `m=source_lfpMember D(FST(q:kname#kexpr))`] THEN
    MP_TAC(SPECL[`D:source_lfp_datum`;`FST(q:kname#kexpr)`]SOURCE_LFP_MEMBER_SELECTED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(source_owner_typed_spec SOURCE_POS_GRADED_GROUP_INDICES
   ["j",`slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;"hi",`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    "holeBase",`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM(ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`)] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM(ASSUME `m=source_lfpMember D(FST(q:kname#kexpr))`)] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels params trueFrame(source_lfpIndices D m)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
   `levels:kname->num`;`params:num->V`;`trueFrame:num->V`;`values:V list`]
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM]SOURCE_TELE_EQ_SPINE)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(fun th->MATCH_MP_TAC(fst(EQ_IMP_RULE th))) THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_positivity_current_typed_indices_theorems=["SOURCE_POS_CURRENT_TYPED_INDICES",SOURCE_POS_CURRENT_TYPED_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CURRENT TYPED INDICES VERIFIED] %s\n%!" name)source_positivity_current_typed_indices_theorems;;
