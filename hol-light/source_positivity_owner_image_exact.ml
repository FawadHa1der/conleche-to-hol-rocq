(* The indexed inherited hole restores to its owner's exact key syntax.
   This is the operational counterpart of the checked owner readback law. *)
open Con_leche;;
open Source_group_hole_image_exact;;
open Source_positivity_owner_position;;
open Source_positivity_owner_frame;;
open Source_positivity_indexed_parent_frame;;
open Source_positivity_node_frames;;
open Source_positivity_tree;;
open Source_nest_records;;
let SOURCE_POS_OWNER_IMAGE_EXACT = prove
 (`!ts ctx rows b i owner h r env.
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h /\
   source_posNodeFrame r env ctx(source_posIndexedNode rows owner) ==>
   source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows b))(source_hiAt ctx 0+i)=
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))
      (source_keyLevels(source_posKey(source_posIndexedNode rows owner))))
     (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
    `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_POSITION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `LENGTH(source_posAnc(source_posIndexedNode rows owner))<=i /\
   ?prefix. source_posAnc(source_posIndexedNode rows b)=APPEND prefix(source_posExtendedStack ctx(source_posIndexedNode rows owner))`
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `prefix:source_nest_hole list` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx 0+i=source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner)))+
    (i-LENGTH(source_posAnc(source_posIndexedNode rows owner)))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN ASM_MESON_TAC[SUB_ADD;ADD_SYM];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`source_posAnc(source_posIndexedNode rows owner)`;`prefix:source_nest_hole list`;
    `source_keyLevels(source_posKey(source_posIndexedNode rows owner))`;
    `source_keyArgs(source_posKey(source_posIndexedNode rows owner))`;`source_posGroup(source_posIndexedNode rows owner)`;
    `i-LENGTH(source_posAnc(source_posIndexedNode rows owner))`;`p:kname#kexpr`]
    SOURCE_EXTENDED_GROUP_HOLE_IMAGE_EXACT) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `source_posNodeFrame r env ctx(source_posIndexedNode rows owner)` THEN
      REWRITE_TAC[SOURCE_POS_NODE_FRAME;GSYM ALL_MEM] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[SOURCE_POS_EXTENDED_STACK;SOURCE_HOLEKEY;SOURCE_KEYNAME]]);;
let source_positivity_owner_image_exact_theorems=["SOURCE_POS_OWNER_IMAGE_EXACT",SOURCE_POS_OWNER_IMAGE_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER IMAGE EXACT VERIFIED] %s\n%!" name)source_positivity_owner_image_exact_theorems;;
