(* The actual child occurrence inherits all older admissible holes and
   receives the calling group's candidate holes under the added-own law. *)
open Con_leche;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_bulk_syntax;;
open Source_nest_records;;
open Source_positivity_admissible_values;;
open Source_positivity_child_owners;;
open Source_positivity_group_holes;;
open Source_positivity_ambient_values;;
open Source_candidate_hole_prefix;;
open Source_candidate_hole_admissible;;
open Source_stored_group_values;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
open Source_positivity_readback_context;;
open Source_admissible_carrier_holes;;
open Source_member_holes;;
open Set_model_nested_kit;;
let SOURCE_POS_AMBIENT_CHILD_GROUP_HOLE_VALUES = prove
 (`!S cval env phi rootPhi ctx base blocks current rows initial dt target b child prog us ds grp sigma params X G.
   SetTheory S /\ ~(b=0) /\ b<child /\ source_posParent rows child=b /\
   source_posAnc(source_posIndexedNode rows b)=prog /\
   source_posAncestor rows child=source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list) /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   source_lfpFormerRecord S(source_posDatum blocks current rows b)env cval /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames(source_posDatum blocks current rows b))) /\
   c_inTupleSpace(st_core S)
    (source_lfpLevel(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b))
    (source_lfpWidth(source_posDatum blocks current rows b))
    (source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b)params)X /\
   (!m. m<source_lfpWidth(source_posDatum blocks current rows b) ==>
    source_teleEq S(source_lfpFrozenValues(source_posDatum blocks current rows b))
     (source_lfpFrozenEnv(source_posDatum blocks current rows b))(source_posLevels blocks current rows phi b)
     params(source_posTrueFrame S cval env phi ctx rows initial dt target b)
     (source_lfpIndices(source_posDatum blocks current rows b)m)) ==>
   !slot h. source_nestHoleAt ctx(source_posAncestor rows child)slot=SOME h ==>
    let owner=source_posOwnerAt ctx rows child slot in
    source_lfpHoleAdmissible S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows initial dt target owner)owner
     (source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h)))
     (c_nestAddOwn(st_core S)G b(source_lfpWidth(source_posDatum blocks current rows b))
       (source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b)
        (source_posTrueFrame S cval env phi ctx rows initial dt target b))X)
     (source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows b)
       (source_posLevels blocks current rows phi b)params X grp)sigma
       (source_hiAt ctx(LENGTH(source_posAncestor rows child))-1-slot))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`slot:num`;`h:source_nest_hole`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_posAncestor rows b=prog` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=source_hiAt ctx 0+LENGTH(prog:source_nest_hole list)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC];ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THENL
   [SUBGOAL_THEN `source_nestHoleAt ctx prog slot=SOME h` ASSUME_TAC THENL
     [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
       `grp:(kname#kexpr)list`;`slot:num`]SOURCE_POS_GROUP_OLD_HOLE) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_posOwnerAt ctx rows child slot=source_posOwnerAt ctx rows b slot` ASSUME_TAC THENL
     [ASM_CASES_TAC `slot<source_hiAt ctx 0` THENL
       [ASM_REWRITE_TAC[SOURCE_POS_OWNER_AT];ALL_TAC] THEN
      SUBGOAL_THEN `source_hiAt ctx 0<=slot /\ slot=source_hiAt ctx 0+(slot-source_hiAt ctx 0)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
      SUBGOAL_THEN `slot-source_hiAt ctx 0<LENGTH(prog:source_nest_hole list)` ASSUME_TAC THENL
       [MP_TAC(ISPECL[`slot:num`;`source_hiAt ctx 0`;`LENGTH(prog:source_nest_hole list)`]SOURCE_BULK_SUB_LT) THEN ASM_MESON_TAC[];ALL_TAC] THEN
      MP_TAC(ISPECL[`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;`b:num`;`child:num`;
       `slot-source_hiAt ctx 0`]SOURCE_POS_CHILD_INHERITED_OWNER) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    ONCE_REWRITE_TAC[ASSUME `source_posAncestor rows child=source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)`] THEN
    REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI] THEN
    ONCE_REWRITE_TAC[ASSUME `source_posOwnerAt ctx rows child slot=source_posOwnerAt ctx rows b slot`] THEN
    SUBGOAL_THEN `source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows b)
      (source_posLevels blocks current rows phi b)params X grp)sigma
      ((source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH grp)-1-slot)=sigma(source_hiAt ctx(LENGTH(prog:source_nest_hole list))-1-slot)` SUBST1_TAC THENL
     [MP_TAC(ISPECL[`source_lfpGroupValues S(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b)params X grp`;
       `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`slot:num`;`sigma:num->V`]SOURCE_HOLE_PREFIX_VALUE) THEN
      ASM_REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_LFP_HOLE_ADMISSIBLE_MONO THEN EXISTS_TAC `G:num->num->V->V->bool` THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma`) THEN
      REWRITE_TAC[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;LET_DEF;LET_END_DEF] THEN ASM_MESON_TAC[];
      REWRITE_TAC[C_NEST_ADD_OWN] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=slot /\
    slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `?p:kname#kexpr. source_nthOption grp(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=SOME p /\
   h=SourceNestHole(SourceNestKey(FST p)us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`
    (X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ASSUME `source_nestHoleAt ctx(source_posAncestor rows child)slot=SOME h`) THEN
    ONCE_REWRITE_TAC[ASSUME `source_posAncestor rows child=source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
     [ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`] THEN
    REWRITE_TAC[SOURCE_POS_GROUP_NEW_HOLE;SOURCE_OPTION_MAP_SOME];ALL_TAC] THEN
  SUBGOAL_THEN `source_posOwnerAt ctx rows child slot=b` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;`b:num`;`child:num`;
     `LENGTH(prog:source_nest_hole list)+(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`]SOURCE_POS_CHILD_CURRENT_OWNER) THEN
    ASM_REWRITE_TAC[LE_ADD;ADD_ASSOC] THEN ASM_MESON_TAC[ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpMember(source_posDatum blocks current rows b)(FST(p:kname#kexpr))<
    source_lfpWidth(source_posDatum blocks current rows b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_FORMER_RECORD;SOURCE_NTH_OPTION_RUN;MEM_EL;MEM_MAP];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `source_posAncestor rows child=source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)`;
   ASSUME `source_posOwnerAt ctx rows child slot=b`;
   ASSUME `h=SourceNestHole(SourceNestKey(FST(p:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`] THEN
  REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI;SOURCE_HOLEKEY;SOURCE_KEYNAME] THEN
  REWRITE_TAC[MATCH_MP(SPECL[`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
   `rows:(source_pos_tree#num#num)list`;`phi:kname->num`;`rootPhi:kname->num`;`b:num`]
   SOURCE_POS_AMBIENT_LEVELS_NONROOT)(ASSUME `~(b=0)`)] THEN
  SUBGOAL_THEN `source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows b)
    (source_posLevels blocks current rows phi b)params X grp)sigma
    ((source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH grp)-1-slot)=
    source_lfpHole S(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b)params X
     (source_lfpMember(source_posDatum blocks current rows b)(FST(p:kname#kexpr)))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV o RAND_CONV)[ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`] THEN
    REWRITE_TAC[SOURCE_BLOCK_HOLE_INDEX] THEN MATCH_MP_TAC SOURCE_LFP_GROUP_VALUE_AT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CANDIDATE_HOLE_ADMISSIBLE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_positivity_ambient_child_hole_values_theorems=["SOURCE_POS_AMBIENT_CHILD_GROUP_HOLE_VALUES",SOURCE_POS_AMBIENT_CHILD_GROUP_HOLE_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT CHILD HOLE VALUES VERIFIED] %s\n%!" name)source_positivity_ambient_child_hole_values_theorems;;
