(* The actual nested image function constructs its semantic frame from
   the restored expressions. Its closure comes from the concrete stack. *)
open Con_leche;;
open Source_partial_reading;;
open Source_nested_image_closure;;
let SOURCE_NEST_READBACK_IMAGES = prove
 (`!S cval env phi ctx prog ds dt target.
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) ==>
   source_partialImages S cval env phi(source_nestHoleImg ctx prog)ds dt
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)ds dt target)target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READBACK_PARTIAL_IMAGES THEN
  MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`]SOURCE_NEST_HOLE_IMG_BVAR_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_NEST_READBACK_READING = prove
 (`!e S cval env phi ctx prog ds dt target xs.
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_fvarRange e<=ds /\ source_bvarBound e<=LENGTH xs ==>
   interp S cval env(source_closeN dt(LENGTH xs)(source_replaceFVars(source_nestHoleImg ctx prog)e))phi
     (source_consValues xs target)=
   interp S cval env(source_closeN ds(LENGTH xs)e)phi
     (source_consValues xs(source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)ds dt target))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PARTIAL_REPLACEMENT_READING THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NEST_READBACK_IMAGES THEN ASM_REWRITE_TAC[]);;
let source_nest_readback_theorems=[
 "SOURCE_NEST_READBACK_IMAGES",SOURCE_NEST_READBACK_IMAGES;
 "SOURCE_NEST_READBACK_READING",SOURCE_NEST_READBACK_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NEST READBACK VERIFIED] %s\n%!" name)source_nest_readback_theorems;;
