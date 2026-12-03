(* Generated field opening preserves the exact inherited owner image.
   K.53 can therefore compare that actual key, including cached owners. *)
open Con_leche;;
open Source_positivity_owner_image_exact;;
open Source_field_open_images;;
open Source_block_telescope;;
open Source_nest_records;;
let SOURCE_POS_OWNER_OPENED_IMAGE_EXACT = prove
 (`!ts ctx rows b i owner h r env f d dt.
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h /\
   source_posNodeFrame r env ctx(source_posIndexedNode rows owner) /\
   (!j. j<source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b))) ==>
    f j=source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows b))j) /\
   source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b)))<=d ==>
   source_fieldOpenImages f d dt(source_hiAt ctx 0+i)=
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))
      (source_keyLevels(source_posKey(source_posIndexedNode rows owner))))
     (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx 0+i<source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b)))` ASSUME_TAC THENL
   [SUBGOAL_THEN `i<LENGTH(source_posAnc(source_posIndexedNode rows b))` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_REVERSE];
      REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC;LT_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx 0+i<d` ASSUME_TAC THENL [ASM_MESON_TAC[LTE_TRANS];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_OPEN_IMAGES] THEN MATCH_MP_TAC SOURCE_POS_OWNER_IMAGE_EXACT THEN
  MAP_EVERY EXISTS_TAC[`ts:source_pos_tree list`;`r:source_calls`;`env:kenv`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_owner_opened_image_theorems=[
 "SOURCE_POS_OWNER_OPENED_IMAGE_EXACT",SOURCE_POS_OWNER_OPENED_IMAGE_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER OPENED IMAGE VERIFIED] %s\n%!" name)source_positivity_owner_opened_image_theorems;;
