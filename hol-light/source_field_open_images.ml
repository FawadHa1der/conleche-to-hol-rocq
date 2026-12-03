(* Restore the existing prefix and relocate only freshly opened field
   variables. This is the exact substitution used by generated openings. *)
open Con_leche;;
open Source_hole_readback;;
open Source_opened_placeholders;;
let SOURCE_FIELD_OPEN_IMAGES = new_definition
 `source_fieldOpenImages f hi dt i=if i<hi then f i else SOME(EFVar(dt+(i-hi))(ESort LZero))`;;
let SOURCE_FIELD_OPEN_IMAGES_CLOSED = prove
 (`!f hi dt. (!i h. f i=SOME h ==> source_bvarBound h=0) ==>
   !i h. source_fieldOpenImages f hi dt i=SOME h ==> source_bvarBound h=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[SOURCE_BVARBOUND]);;
let SOURCE_FIELD_OPEN_IMAGES_FRESH = prove
 (`!f hi dt i. source_fieldOpenImages f hi dt(hi+i)=SOME(EFVar(dt+i)(ESort LZero))`,
  REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES;GSYM NOT_LE;LE_ADD;ADD_SUB2]);;
let SOURCE_FIELD_OPEN_IMAGES_BELOW = prove
 (`!e f hi dt. source_fvarRange e<=hi ==>
   source_replaceFVars(source_fieldOpenImages f hi dt)e=source_replaceFVars f e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_FVARS_CONGR_BELOW THEN
  EXISTS_TAC `hi:num` THEN ASM_SIMP_TAC[SOURCE_FIELD_OPEN_IMAGES]);;
let SOURCE_OPEN_PHS_ERASE = prove
 (`!n d. MAP source_eraseFVarTys(source_openPhs n d)=source_openPhs n d`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_OPEN_PHS;MAP;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
  REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN ASM_REWRITE_TAC[]);;
let source_field_open_images_theorems=[
 "SOURCE_FIELD_OPEN_IMAGES_CLOSED",SOURCE_FIELD_OPEN_IMAGES_CLOSED;
 "SOURCE_FIELD_OPEN_IMAGES_FRESH",SOURCE_FIELD_OPEN_IMAGES_FRESH;
 "SOURCE_FIELD_OPEN_IMAGES_BELOW",SOURCE_FIELD_OPEN_IMAGES_BELOW;
 "SOURCE_OPEN_PHS_ERASE",SOURCE_OPEN_PHS_ERASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD OPEN IMAGES VERIFIED] %s\n%!" name)source_field_open_images_theorems;;
