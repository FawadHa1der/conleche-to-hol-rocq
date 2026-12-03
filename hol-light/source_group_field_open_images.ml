(* Field restoration retains both the current mutual group and the older
   owner images. No candidate/true-frame identification is used. *)
open Con_leche;;
open Source_group_hole_image_exact;;
open Source_field_open_images;;
open Source_positivity_owner_opened_image;;
open Source_positivity_tree;;
open Source_positivity_readback_context;;
open Source_positivity_derivation;;
open Source_hole_readback;;
open Source_nest_records;;
open Source_block_telescope;;
let SOURCE_GROUP_RESTORE_OLD_PREFIX = prove
 (`!ctx prog us ds (grp:(kname#kexpr)list) f.
   (!j. j<source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list))) ==>
    f j=source_nestHoleImg ctx(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list))j) ==>
   !j. j<source_hiAt ctx(LENGTH prog) ==> f j=source_nestHoleImg ctx prog j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `j<source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI] THEN
    MP_TAC(ASSUME `j<source_hiAt ctx(LENGTH(prog:source_nest_hole list))`) THEN MESON_TAC[LTE_TRANS;LE_ADD];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `source_nestHoleImg ctx(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list))j` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SOURCE_POS_GROUP_STACK] THEN MATCH_MP_TAC SOURCE_NEST_HOLE_IMG_APPEND THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_GROUP_FIELD_OPEN_IMAGE = prove
 (`!ctx prog us ds (grp:(kname#kexpr)list) j q f d dt.
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds /\
   source_nthOption grp j=SOME q /\
   source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)))<=d /\
   (!i. i<source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list))) ==>
    f i=source_nestHoleImg ctx(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list))i) ==>
   source_fieldOpenImages f d dt(source_hiAt ctx(LENGTH prog)+j)=
    SOME(mkAppN(EConst(FST q)us)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption(grp:(kname#kexpr)list)j=SOME q`) THEN MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+j<
   source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI;LT_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+j<d` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+j<source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)))`) THEN
    MP_TAC(ASSUME `source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)))<=d`) THEN MESON_TAC[LTE_TRANS];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_OPEN_IMAGES] THEN MATCH_MP_TAC SOURCE_GROUP_HOLE_IMAGE_EXACT THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_GROUP_OWNER_FIELD_OPEN_IMAGE = prove
 (`!ts ctx rows b i owner h r env f d dt us ds (grp:(kname#kexpr)list).
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h /\
   source_posNodeFrame r env ctx(source_posIndexedNode rows owner) /\
   (!j. j<source_hiAt ctx(LENGTH(source_posGroupStack ctx(source_posAnc(source_posIndexedNode rows b))us ds (grp:(kname#kexpr)list))) ==>
    f j=source_nestHoleImg ctx(source_posGroupStack ctx(source_posAnc(source_posIndexedNode rows b))us ds (grp:(kname#kexpr)list))j) /\
   source_hiAt ctx(LENGTH(source_posGroupStack ctx(source_posAnc(source_posIndexedNode rows b))us ds (grp:(kname#kexpr)list)))<=d ==>
   source_fieldOpenImages f d dt(source_hiAt ctx 0+i)=
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))
      (source_keyLevels(source_posKey(source_posIndexedNode rows owner))))
     (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`;`r:source_calls`;`env:kenv`;`f:num->kexpr option`;
   `d:num`;`dt:num`]SOURCE_POS_OWNER_OPENED_IMAGE_EXACT) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC SOURCE_GROUP_RESTORE_OLD_PREFIX THEN
    MAP_EVERY EXISTS_TAC[`us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`] THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ASSUME `source_hiAt ctx(LENGTH(source_posGroupStack ctx(source_posAnc(source_posIndexedNode rows b))us ds (grp:(kname#kexpr)list)))<=d`) THEN
    REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI] THEN MESON_TAC[LE_TRANS;LE_ADD]];DISCH_THEN ACCEPT_TAC]);;
let source_group_field_open_images_theorems=[
 "SOURCE_GROUP_RESTORE_OLD_PREFIX",SOURCE_GROUP_RESTORE_OLD_PREFIX;
 "SOURCE_GROUP_FIELD_OPEN_IMAGE",SOURCE_GROUP_FIELD_OPEN_IMAGE;
 "SOURCE_GROUP_OWNER_FIELD_OPEN_IMAGE",SOURCE_GROUP_OWNER_FIELD_OPEN_IMAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP FIELD OPEN IMAGES VERIFIED] %s\n%!" name)source_group_field_open_images_theorems;;
