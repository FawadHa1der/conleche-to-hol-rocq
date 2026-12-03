(* An executed group-hole lookup selects a real member of its computed
   nonroot owner. This covers both the new mutual group and inherited
   ancestor holes, without a supplied owner-member certificate. *)
open Con_leche;;
open Source_positivity_group_holes;;
open Source_positivity_hole_cases;;
open Source_positivity_owner_frame;;
open Source_positivity_owner_hole;;
open Source_positivity_admissible_values;;
open Source_positivity_node_frames;;
open Source_nest_records;;
open Source_block_shape;;
open Source_block_telescope;;
let SOURCE_POS_GROUP_HOLE_OWNER_MEMBER = prove
 (`!roots r env ctx rows b t prog us ds (grp:(kname#kexpr)list) slot h owner.
   rows=source_posAnnotateForest roots 1 0 /\
   ALL(\t. source_posOcc t=[])roots /\ ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   1<=b /\ b<1+LENGTH(source_posForest roots) /\
   t=source_posIndexedNode rows b /\ prog=source_posAnc t /\
   us=source_keyLevels(source_posKey t) /\ ds=source_keyArgs(source_posKey t) /\ grp=source_posGroup t /\
   source_nestHoleAt ctx(source_posGroupStack ctx prog us ds grp)slot=SOME h /\
   owner=(if slot<source_hiAt ctx(LENGTH prog) then source_posOwnerAt ctx rows b slot else b) /\
   ~(owner=0) ==>
   owner<1+LENGTH(source_posForest roots) /\
   MEM(source_keyName(source_holeKey h))(MAP FST(source_posGroup(source_posIndexedNode rows owner)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THENL
   [SUBGOAL_THEN `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot` ASSUME_TAC THENL
     [ACCEPT_TAC(REWRITE_RULE[ASSUME `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]
       (ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx rows b slot else b)`));ALL_TAC] THEN
    SUBGOAL_THEN `~(slot<source_hiAt ctx 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN MP_TAC(REWRITE_RULE[SOURCE_POS_OWNER_AT;ASSUME `slot<source_hiAt ctx 0`]
       (ASSUME `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot`)) THEN
      REWRITE_TAC[ASSUME `~(owner=0)`];ALL_TAC] THEN
    SUBGOAL_THEN `source_nestHoleAt ctx prog slot=SOME h` ASSUME_TAC THENL
     [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
       `grp:(kname#kexpr)list`;`slot:num`]SOURCE_POS_GROUP_OLD_HOLE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[ASSUME `~(slot<source_hiAt ctx 0)`] THEN
     DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `owner=source_posOwner (rows:(source_pos_tree#num#num)list) b i` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot`;SOURCE_POS_OWNER_AT;
       ASSUME `~(slot<source_hiAt ctx 0)`;ASSUME `slot=source_hiAt ctx 0+i`;ADD_SUB2];ALL_TAC] THEN
    SUBGOAL_THEN `source_posOwnerOrigin roots ctx rows b i owner` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `owner=source_posOwner (rows:(source_pos_tree#num#num)list) b i`] THEN
      MATCH_MP_TAC SOURCE_POS_OWNER_FRAME THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[GSYM(ASSUME `t=source_posIndexedNode rows b`);GSYM(ASSUME `prog=source_posAnc t`)] THEN
      FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ASSUME `source_posOwnerOrigin roots ctx rows b i owner`) THEN REWRITE_TAC[SOURCE_POS_OWNER_ORIGIN] THEN MESON_TAC[];
      MP_TAC(SPECL[`roots:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
       `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_DATA) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[GSYM(ASSUME `t=source_posIndexedNode rows b`);GSYM(ASSUME `prog=source_posAnc t`)] THEN FIRST_ASSUM ACCEPT_TAC];
       DISCH_THEN(X_CHOOSE_THEN `q:kname#kexpr` STRIP_ASSUME_TAC)] THEN
      REWRITE_TAC[ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))
        (source_keyLevels(source_posKey(source_posIndexedNode rows owner)))
        (source_keyArgs(source_posKey(source_posIndexedNode rows owner))))
        (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))`;SOURCE_HOLEKEY;SOURCE_KEYNAME] THEN
      REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `q:kname#kexpr` THEN CONJ_TAC THENL [REFL_TAC;FIRST_ASSUM ACCEPT_TAC]];
    SUBGOAL_THEN `(owner:num)=b` ASSUME_TAC THENL
     [ACCEPT_TAC(REWRITE_RULE[ASSUME `~(slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`]
       (ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx rows b slot else b)`));ALL_TAC] THEN
    SUBGOAL_THEN `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH prog))` ASSUME_TAC THENL
     [MP_TAC(ASSUME `~(slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`) THEN MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
    SUBGOAL_THEN `?q:kname#kexpr. source_nthOption grp(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=SOME q /\
     h=SourceNestHole(SourceNestKey(FST q)us ds)(source_hiAt ctx(LENGTH prog))`
     (X_CHOOSE_THEN `q:kname#kexpr` STRIP_ASSUME_TAC) THENL
     [MP_TAC(ASSUME `source_nestHoleAt ctx(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))slot=SOME h`) THEN
      GEN_REWRITE_TAC(LAND_CONV o LAND_CONV o RAND_CONV)
       [ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH prog))`] THEN
      REWRITE_TAC[SOURCE_POS_GROUP_NEW_HOLE;SOURCE_OPTION_MAP_SOME];ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(owner:num)=b`;GSYM(ASSUME `t=source_posIndexedNode rows b`);
     GSYM(ASSUME `grp=source_posGroup t`);ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`;
     SOURCE_HOLEKEY;SOURCE_KEYNAME] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `q:kname#kexpr` THEN CONJ_TAC THENL [REFL_TAC;
       MP_TAC(ASSUME `source_nthOption(grp:(kname#kexpr)list)(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=SOME q`) THEN
       REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL]]]]);;
let source_positivity_group_owner_member_theorems=[
 "SOURCE_POS_GROUP_HOLE_OWNER_MEMBER",SOURCE_POS_GROUP_HOLE_OWNER_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP OWNER MEMBER VERIFIED] %s\n%!" name)source_positivity_group_owner_member_theorems;;
