(* Actual group-hole lookup determines the precise nonroot owner and its
   restored key. Both newly added mutual members and older owner frames
   are recovered from the finite checked forest. *)
open Con_leche;;
open Source_group_field_open_images;;
open Source_positivity_group_holes;;
open Source_positivity_hole_cases;;
open Source_positivity_owner_frame;;
open Source_positivity_owner_domain;;
open Source_positivity_node_frames;;
open Source_positivity_admissible_values;;
open Source_positivity_tree;;
open Source_positivity_readback_context;;
open Source_nest_records;;
open Source_block_telescope;;
open Source_block_shape;;
let SOURCE_POS_GROUP_HOLE_OWNER_IMAGE = prove
 (`!ts r env ctx rows b t prog us ds (grp:(kname#kexpr)list) slot h owner f d dt.
   rows=source_posAnnotateForest ts 1 0 /\
   ALL(\t. source_posOcc t=[])ts /\ ALL(source_posNodeFrame r env ctx)(source_posForest ts) /\
   1<=b /\ b<1+LENGTH(source_posForest ts) /\
   t=source_posIndexedNode rows b /\ prog=source_posAnc t /\
   us=source_keyLevels(source_posKey t) /\ ds=source_keyArgs(source_posKey t) /\ grp=source_posGroup t /\
   source_nestHoleAt ctx(source_posGroupStack ctx prog us ds grp)slot=SOME h /\
   owner=(if slot<source_hiAt ctx(LENGTH prog) then source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot else b) /\ ~(owner=0) /\
   (!j. j<source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds grp)) ==>
    f j=source_nestHoleImg ctx(source_posGroupStack ctx prog us ds grp)j) /\
   source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds grp))<=d ==>
   owner<1+LENGTH(source_posForest ts) /\
   source_posNodeFrame r env ctx(source_posIndexedNode rows owner) /\
   source_fieldOpenImages f d dt slot=
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))
      (source_keyLevels(source_posKey(source_posIndexedNode rows owner))))
     (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posNodeFrame r env ctx t` ASSUME_TAC THENL
   [SUBGOAL_THEN `MEM(t:source_pos_tree)(source_posForest ts)` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `(t:source_pos_tree)=source_posIndexedNode rows b`;ASSUME `rows=source_posAnnotateForest ts 1 0`] THEN
      MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(ASSUME `ALL(source_posNodeFrame r env ctx)(source_posForest ts)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `t:source_pos_tree`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  ASM_CASES_TAC `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THENL
   [SUBGOAL_THEN `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot` ASSUME_TAC THENL
     [ACCEPT_TAC(REWRITE_RULE[ASSUME `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]
       (ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot else b)`));ALL_TAC] THEN
    SUBGOAL_THEN `~(slot<source_hiAt ctx 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN MP_TAC(REWRITE_RULE[SOURCE_POS_OWNER_AT;ASSUME `slot<source_hiAt ctx 0`]
       (ASSUME `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot`)) THEN
      REWRITE_TAC[ASSUME `~(owner=0)`];ALL_TAC] THEN
    SUBGOAL_THEN `source_nestHoleAt ctx prog slot=SOME h` ASSUME_TAC THENL
     [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
       `grp:(kname#kexpr)list`;`slot:num`]SOURCE_POS_GROUP_OLD_HOLE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[ASSUME `~(slot<source_hiAt ctx 0)`] THEN
     DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `owner=source_posOwner (rows:(source_pos_tree#num#num)list) b i` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot`;SOURCE_POS_OWNER_AT;
       ASSUME `~(slot<source_hiAt ctx 0)`;ASSUME `slot=source_hiAt ctx 0+i`;ADD_SUB2];ALL_TAC] THEN
    SUBGOAL_THEN `source_posOwnerOrigin ts ctx rows b i owner` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `owner=source_posOwner (rows:(source_pos_tree#num#num)list) b i`] THEN
      MATCH_MP_TAC SOURCE_POS_OWNER_FRAME THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[GSYM(ASSUME `(t:source_pos_tree)=source_posIndexedNode rows b`);GSYM(ASSUME `prog=source_posAnc t`)] THEN
      FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `owner<1+LENGTH(source_posForest ts) /\ 1<=owner` STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `source_posOwnerOrigin ts ctx rows b i owner`) THEN REWRITE_TAC[SOURCE_POS_OWNER_ORIGIN] THEN MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_posNodeFrame r env ctx(source_posIndexedNode rows owner)` ASSUME_TAC THENL
     [SUBGOAL_THEN `MEM(source_posIndexedNode rows owner)(source_posForest ts)` ASSUME_TAC THENL
       [REWRITE_TAC[ASSUME `rows=source_posAnnotateForest ts 1 0`] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
      MP_TAC(ASSUME `ALL(source_posNodeFrame r env ctx)(source_posForest ts)`) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `source_posIndexedNode rows owner`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[ASSUME `slot=source_hiAt ctx 0+i`] THEN
    MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;`b:num`;
     `i:num`;`owner:num`;`h:source_nest_hole`;`r:source_calls`;`env:kenv`;`f:num->kexpr option`;`d:num`;`dt:num`;
     `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`]SOURCE_GROUP_OWNER_FIELD_OPEN_IMAGE) THEN
    REWRITE_TAC[GSYM(ASSUME `(t:source_pos_tree)=source_posIndexedNode rows b`);GSYM(ASSUME `prog=source_posAnc t`)] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `(owner:num)=b` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[ASSUME `~(slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`]
     (ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot else b)`));ALL_TAC] THEN
  SUBGOAL_THEN `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH prog))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~(slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`) THEN MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `?q:kname#kexpr. source_nthOption grp(slot-source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=SOME q /\
   h=SourceNestHole(SourceNestKey(FST q)us ds)(source_hiAt ctx(LENGTH prog))`
   (X_CHOOSE_THEN `q:kname#kexpr` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ASSUME `source_nestHoleAt ctx(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))slot=SOME h`) THEN
    GEN_REWRITE_TAC(LAND_CONV o LAND_CONV o RAND_CONV)
     [ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH prog))`] THEN
    REWRITE_TAC[SOURCE_POS_GROUP_NEW_HOLE;SOURCE_OPTION_MAP_SOME];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(owner:num)=b`;GSYM(ASSUME `(t:source_pos_tree)=source_posIndexedNode rows b`)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[ASSUME `h=SourceNestHole(SourceNestKey(FST(q:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`;
   SOURCE_HOLEKEY;SOURCE_KEYNAME;GSYM(ASSUME `prog=source_posAnc t`);GSYM(ASSUME `us=source_keyLevels(source_posKey t)`);
   GSYM(ASSUME `ds=source_keyArgs(source_posKey t)`)] THEN
  GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)
   [ASSUME `slot=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(slot-source_hiAt ctx(LENGTH prog))`] THEN
  MATCH_MP_TAC SOURCE_GROUP_FIELD_OPEN_IMAGE THEN EXISTS_TAC `grp:(kname#kexpr)list` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(ASSUME `source_posNodeFrame r env ctx t`) THEN REWRITE_TAC[SOURCE_POS_NODE_FRAME;
   GSYM(ASSUME `prog=source_posAnc t`);GSYM(ASSUME `ds=source_keyArgs(source_posKey t)`);GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_positivity_group_owner_image_theorems=["SOURCE_POS_GROUP_HOLE_OWNER_IMAGE",SOURCE_POS_GROUP_HOLE_OWNER_IMAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP OWNER IMAGE VERIFIED] %s\n%!" name)source_positivity_group_owner_image_theorems;;
