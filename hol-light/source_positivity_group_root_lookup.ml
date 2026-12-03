(* Owner zero in an executed nested group is an actual root hole.
   A valid inherited stack position has a strictly positive forest owner. *)
open Con_leche;;
open Source_positivity_group_holes;;
open Source_positivity_hole_cases;;
open Source_positivity_owner_frame;;
open Source_positivity_admissible_values;;
open Source_recursive_root_occurrences;;
open Source_nest_records;;
let SOURCE_POS_GROUP_ROOT_HOLE_LOOKUP = prove
 (`!forest r env ctx rows b prog us ds (grp:(kname#kexpr)list) slot h.
   rows=source_posAnnotateForest forest 1 0 /\
   ALL(\t. source_posOcc t=[])forest /\ ALL(source_posNodeFrame r env ctx)(source_posForest forest) /\
   1<=b /\ b<1+LENGTH(source_posForest forest) /\ prog=source_posAnc(source_posIndexedNode rows b) /\
   source_nestHoleAt ctx(source_posGroupStack ctx prog us ds grp)slot=SOME h /\
   (if slot<source_hiAt ctx(LENGTH prog) then source_posOwnerAt ctx rows b slot else b)=0 ==>
   source_nestHoleAt ctx[]slot=SOME h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
   [ASM_CASES_TAC `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[ASSUME `~(slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`]
     (ASSUME `(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then
       source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot else b)=0`)) THEN
    MP_TAC(ASSUME `1<=b`) THEN MESON_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot=0` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[ASSUME `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]
     (ASSUME `(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then
       source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot else b)=0`));ALL_TAC] THEN
  SUBGOAL_THEN `source_nestHoleAt ctx prog slot=SOME h` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
     `grp:(kname#kexpr)list`;`slot:num`]SOURCE_POS_GROUP_OLD_HOLE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  ASM_CASES_TAC `slot<source_hiAt ctx 0` THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`slot:num`]SOURCE_NEST_ROOT_LOOKUP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[ASSUME `~(slot<source_hiAt ctx 0)`] THEN
   DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_posOwner (rows:(source_pos_tree#num#num)list) b i=0` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[SOURCE_POS_OWNER_AT;ASSUME `~(slot<source_hiAt ctx 0)`;
     ASSUME `slot=source_hiAt ctx 0+i`;ADD_SUB2]
     (ASSUME `source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) b slot=0`));ALL_TAC] THEN
  MP_TAC(SPECL[`b:num`;`forest:source_pos_tree list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `rows:(source_pos_tree#num#num)list`;`i:num`]SOURCE_POS_OWNER_FRAME) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[GSYM(ASSUME `prog=source_posAnc(source_posIndexedNode rows b)`)] THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[SOURCE_POS_OWNER_ORIGIN;ASSUME `source_posOwner (rows:(source_pos_tree#num#num)list) b i=0`] THEN MESON_TAC[LE_1]]);;
let source_positivity_group_root_lookup_theorems=["SOURCE_POS_GROUP_ROOT_HOLE_LOOKUP",SOURCE_POS_GROUP_ROOT_HOLE_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP ROOT LOOKUP VERIFIED] %s\n%!" name)source_positivity_group_root_lookup_theorems;;
