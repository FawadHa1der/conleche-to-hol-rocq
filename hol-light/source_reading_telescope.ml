(* The original telescope and its erased annotations have exactly the same
   closed reading. These facts retain the original generated expression. *)
open Con_leche;;
open Source_reading_bounds;;
open Source_telescope_read;;
open Source_minor_values;;
let SOURCE_ERASE_ABSTRACT = prove
 (`!e d k. source_eraseFVarTys(source_abstract1 d k e)=source_abstract1 d k(source_eraseFVarTys e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_ABSTRACT1] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_ABSTRACT1]) THEN ASM_MESON_TAC[]);;
let SOURCE_ERASE_FORALL = prove
 (`!A B. source_eraseFVarTys(EForall A B)=EForall(source_eraseFVarTys A)(source_eraseFVarTys B)`,
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]);;
let SOURCE_ERASE_TELESCOPE = prove
 (`!fs d body. source_eraseFVarTys(source_closeTelescope fs d body)=
   source_closeTelescope(MAP source_eraseFVarTys fs)d(source_eraseFVarTys body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CLOSE_TELESCOPE;MAP;SOURCE_ERASE_FORALL;SOURCE_ERASE_ABSTRACT]);;
let SOURCE_RAW_FIELD_FRAMES_ERASE = prove
 (`!fs d. source_rawFieldFrames d fs ==> source_rawFieldFrames d(MAP source_eraseFVarTys fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;MAP;SOURCE_ERASE_FRAME] THEN
  ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let SOURCE_READ_CLOSE_TELESCOPE_BOUNDS = prove
 (`!fs d body. source_rawFieldFrames d(MAP source_eraseFVarTys fs) /\
   source_fvarRange body<=d+LENGTH fs /\ source_bvarBound body=0 ==>
   source_readAt d(source_closeTelescope fs d body)=
    source_mkPis(source_readFields d fs)(source_readAt(d+LENGTH fs)body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`MAP source_eraseFVarTys fs`;`d:num`;`source_eraseFVarTys body`]SOURCE_READ_CLOSE_TELESCOPE) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_FRAME;LENGTH_MAP;GSYM SOURCE_ERASE_TELESCOPE;SOURCE_READ_FIELDS_ERASE;
    SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]);;
let SOURCE_GENERATED_MINOR_APPLY_READING = prove
 (`!fs d body S cval env phi rho branch xs.
   SetTheory S /\ source_rawFieldFrames d(MAP source_eraseFVarTys fs) /\
   source_fvarRange body<=d+LENGTH fs /\ source_bvarBound body=0 /\
   st_mem S branch(interp S cval env(source_readAt d(source_closeTelescope fs d body))phi rho) /\
   source_spineFit S cval env phi rho(source_readFields d fs)xs ==>
   st_mem S(spine_apps S branch xs)
    (interp S cval env(source_readAt(d+LENGTH fs)body)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_MK_PIS_APPLY_MEMBER THEN
  EXISTS_TAC `source_readFields d fs` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_READ_CLOSE_TELESCOPE_BOUNDS]);;
let source_reading_telescope_theorems=[
 "SOURCE_ERASE_ABSTRACT",SOURCE_ERASE_ABSTRACT;
 "SOURCE_ERASE_FORALL",SOURCE_ERASE_FORALL;
 "SOURCE_ERASE_TELESCOPE",SOURCE_ERASE_TELESCOPE;
 "SOURCE_RAW_FIELD_FRAMES_ERASE",SOURCE_RAW_FIELD_FRAMES_ERASE;
 "SOURCE_READ_CLOSE_TELESCOPE_BOUNDS",SOURCE_READ_CLOSE_TELESCOPE_BOUNDS;
 "SOURCE_GENERATED_MINOR_APPLY_READING",SOURCE_GENERATED_MINOR_APPLY_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE READING TELESCOPE VERIFIED] %s\n%!" name)source_reading_telescope_theorems;;
