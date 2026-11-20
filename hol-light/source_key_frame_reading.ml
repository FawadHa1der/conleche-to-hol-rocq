(* The image frame is computed from the exact actual parameter/hole list.
   It works for arbitrary candidate holes, without identifying those holes
   with applications of installed named formers. *)
open Con_leche;;
open Source_free_replacement_reading;;
open Source_crest_opened;;
let SOURCE_KEY_IMAGE_FRAME = new_definition
 `source_keyImageFrame S cval env phi d target images base=
   source_consValues(MAP(\h. interp S cval env(source_readAt d h)phi target)images)base`;;
let SOURCE_KEY_MAP_FREE_IMAGES = prove
 (`!ds holes S cval env phi d target base.
   ALL(\h. source_bvarBound h=0)(APPEND ds holes) ==>
   source_freeImages S cval env phi(source_nestKeyMap ds holes)(LENGTH(APPEND ds holes))d
    (source_keyImageFrame S cval env phi d target(APPEND ds holes)base)target`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_FREE_IMAGES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `EL i(APPEND(ds:kexpr list)holes)` THEN REWRITE_TAC[SOURCE_KEY_MAP_APPEND] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;MEM_EL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_KEY_IMAGE_FRAME] THEN
  MP_TAC(SPECL[`MAP(\h. interp S cval env(source_readAt d h)phi target)(APPEND(ds:kexpr list)holes)`;
    `base:num->V`;`i:num`]SOURCE_CONS_VALUES_INDEX) THEN
  ASM_SIMP_TAC[LENGTH_MAP;EL_MAP]);;
let SOURCE_KEY_MAP_READ_AT = prove
 (`!ds holes S cval env phi d target base e.
   ALL(\h. source_bvarBound h=0)(APPEND ds holes) /\
   source_fvarRange e<=LENGTH(APPEND ds holes) /\ source_bvarBound e=0 ==>
   interp S cval env(source_readAt d(source_replaceFVars(source_nestKeyMap ds holes)e))phi target=
    interp S cval env(source_readAt(LENGTH(APPEND ds holes))e)phi
     (source_keyImageFrame S cval env phi d target(APPEND ds holes)base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FREE_REPLACEMENT_READ_AT THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KEY_MAP_FREE_IMAGES THEN ASM_REWRITE_TAC[]);;
let source_key_frame_reading_theorems=[
 "SOURCE_KEY_MAP_FREE_IMAGES",SOURCE_KEY_MAP_FREE_IMAGES;
 "SOURCE_KEY_MAP_READ_AT",SOURCE_KEY_MAP_READ_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE KEY FRAME READING VERIFIED] %s\n%!" name)source_key_frame_reading_theorems;;
