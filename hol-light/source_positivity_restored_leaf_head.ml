(* Relocating fresh binders neither creates root-name occurrences nor
   changes the exact named head restored from an active constructor hole. *)
open Con_leche;;
open Source_field_open_images;;
open Source_hole_image_lookup;;
open Source_hole_restored_arity;;
open Source_restored_leaf_shape;;
open Source_recursive_occurrence_slots;;
open Source_positivity_field_leaf;;
let SOURCE_NAMED_OCC_FIELD_IMAGES = prove
 (`!e f hi dt names. (!i. hi<=i ==> f i=NONE) ==>
   (source_nestOcc names 0 0(source_replaceFVars(source_fieldOpenImages f hi dt)e) <=>
    source_nestOcc names 0 0(source_replaceFVars f e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_REPLACE_FVARS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FIELD_OPEN_IMAGES] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:num->kexpr option)a0=NONE` SUBST1_TAC THENL
     [ASM_MESON_TAC[NOT_LT];REWRITE_TAC[SOURCE_NEST_OCC;LT]];
    REWRITE_TAC[SOURCE_REPLACE_FVARS];REWRITE_TAC[SOURCE_REPLACE_FVARS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC] THEN ASM_MESON_TAC[]]);;
let SOURCE_RESTORED_HOLE_IMAGE_HEAD = prove
 (`!ctx prog e i ty h f.
   source_nestHoleAt ctx prog i=SOME h /\ getAppFn e=EFVar i ty /\ f i=source_nestHoleImg ctx prog i ==>
   getAppFn(source_replaceFVars f e)=EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`;`i:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_IMAGE_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `saved:kexpr list` STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC(LAND_CONV o RAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
  ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;SOURCE_MKAPPN_HEAD;getAppFn]);;
let SOURCE_POS_ACTIVE_LEAF_NAMED_HEAD = prove
 (`!ctx prog leaf roots f.
   source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) ==>
   ?n us. getAppFn(source_replaceFVars f leaf)=EConst n us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[];
    EXISTS_TAC `source_keyName(source_holeKey h)` THEN EXISTS_TAC `source_keyLevels(source_holeKey h)` THEN
    MATCH_MP_TAC SOURCE_RESTORED_HOLE_IMAGE_HEAD THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`i:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE];
    MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`] THEN
    ASM_MESON_TAC[SOURCE_RESTORED_NAMED_LEAF]]);;
let source_positivity_restored_leaf_head_theorems=[
 "SOURCE_NAMED_OCC_FIELD_IMAGES",SOURCE_NAMED_OCC_FIELD_IMAGES;
 "SOURCE_RESTORED_HOLE_IMAGE_HEAD",SOURCE_RESTORED_HOLE_IMAGE_HEAD;
 "SOURCE_POS_ACTIVE_LEAF_NAMED_HEAD",SOURCE_POS_ACTIVE_LEAF_NAMED_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RESTORED LEAF HEAD VERIFIED] %s\n%!" name)source_positivity_restored_leaf_head_theorems;;
