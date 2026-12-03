(* The actual extended group has admissible inherited and own holes at
   every fitting field/argument prefix, without requiring a child node. *)
open Con_leche;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_positivity_group_holes;;
open Source_positivity_ambient_values;;
open Source_candidate_hole_prefix;;
open Source_stored_group_values;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
open Source_positivity_readback_context;;
open Source_admissible_carrier_holes;;
open Set_model_nested_kit;;
let SOURCE_POS_AMBIENT_GROUP_HOLE_ADMISSIBLE = prove
 (`!S cval env phi rootPhi ctx base blocks current rows initial dt target b prog us ds grp sigma params X G xs.
   SetTheory S /\ source_posAncestor rows b=prog /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   source_lfpFormerRecord S(source_posDatum blocks current rows b)env cval /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames(source_posDatum blocks current rows b))) /\
   c_inTupleSpace(st_core S)
    (source_lfpLevel(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b))
    (source_lfpWidth(source_posDatum blocks current rows b))
    (source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)params)X /\
   (!m. m<source_lfpWidth(source_posDatum blocks current rows b) ==>
    source_teleEq S(source_lfpFrozenValues(source_posDatum blocks current rows b))
     (source_lfpFrozenEnv(source_posDatum blocks current rows b))(source_posAmbientLevels blocks current rows phi rootPhi b)
     params(source_posTrueFrame S cval env phi ctx rows initial dt target b)
     (source_lfpIndices(source_posDatum blocks current rows b)m)) ==>
   !slot h. source_nestHoleAt ctx(source_posGroupStack ctx prog us ds grp)slot=SOME h ==>
    let owner=if slot<source_hiAt ctx(LENGTH prog) then source_posOwnerAt ctx rows b slot else b in
    source_lfpHoleAdmissible S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows initial dt target owner)owner
     (source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h)))
     (c_nestAddOwn(st_core S)G b(source_lfpWidth(source_posDatum blocks current rows b))
       (source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)
        (source_posTrueFrame S cval env phi ctx rows initial dt target b))X)
     (source_consValues xs(source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows b)
       (source_posAmbientLevels blocks current rows phi rootPhi b)params X grp)sigma)
       ((source_hiAt ctx(LENGTH prog)+LENGTH grp+LENGTH xs)-1-slot))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`slot:num`;`h:source_nest_hole`] THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `source_nestHoleAt ctx prog slot=SOME h` ASSUME_TAC THENL
     [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
       `grp:(kname#kexpr)list`;`slot:num`]SOURCE_POS_GROUP_OLD_HOLE) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN ASM_REWRITE_TAC[LE_ADD];ALL_TAC] THEN
    REWRITE_TAC[ADD_ASSOC] THEN ASM_SIMP_TAC[SOURCE_HOLE_PREFIX_VALUE] THEN
    MP_TAC(ISPECL[`source_lfpGroupValues S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)params X grp`;
     `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`slot:num`;`sigma:num->V`]SOURCE_HOLE_PREFIX_VALUE) THEN
    ASM_REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SOURCE_LFP_HOLE_ADMISSIBLE_MONO THEN EXISTS_TAC `G:num->num->V->V->bool` THEN CONJ_TAC THENL
     [MP_TAC(last(CONJUNCTS(REWRITE_RULE[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;LET_DEF;LET_END_DEF]
       (ASSUME `source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma`)))) THEN
      DISCH_THEN(MP_TAC o SPECL[`slot:num`;`h:source_nest_hole`]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[C_NEST_ADD_OWN] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=slot /\
    slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `?p:kname#kexpr. source_nthOption grp(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=SOME p /\
   h=SourceNestHole(SourceNestKey(FST p)us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`
    (X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ASSUME `source_nestHoleAt ctx(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))slot=SOME h`) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
     [ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`] THEN
    REWRITE_TAC[SOURCE_POS_GROUP_NEW_HOLE;SOURCE_OPTION_MAP_SOME];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `p:kname#kexpr` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpMember(source_posDatum blocks current rows b)(FST(p:kname#kexpr))<
    source_lfpWidth(source_posDatum blocks current rows b)` ASSUME_TAC THENL
   [SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(source_lfpNames(source_posDatum blocks current rows b))` ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC(ISPECL[`source_posDatum blocks current rows b`;`FST(p:kname#kexpr)`]SOURCE_LFP_MEMBER_SELECTED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2 th)) THEN
    MP_TAC(List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_LFP_FORMER_RECORD]
     (ASSUME `source_lfpFormerRecord S(source_posDatum blocks current rows b)env cval`)))5) THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `h=SourceNestHole(SourceNestKey(FST(p:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`] THEN
  REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME] THEN
  GEN_REWRITE_TAC(RAND_CONV o RAND_CONV o RAND_CONV)
   [ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`] THEN
  MATCH_MP_TAC SOURCE_CANDIDATE_GROUP_PREFIX_ADMISSIBLE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_positivity_ambient_group_hole_admissible_theorems=[
 "SOURCE_POS_AMBIENT_GROUP_HOLE_ADMISSIBLE",SOURCE_POS_AMBIENT_GROUP_HOLE_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT GROUP HOLE ADMISSIBLE VERIFIED] %s\n%!" name)source_positivity_ambient_group_hole_admissible_theorems;;
