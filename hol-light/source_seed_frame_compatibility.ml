(* Canonical seed parameters denote the source class parameters under the
   real root readback. Compatibility permits the different lower bases. *)
open Con_leche;;
open Source_restored_parameter_values;;
open Source_seed_argument_roundtrip;;
open Source_positivity_readback_context;;
open Source_partial_reading;;
open Source_restored_normal_closure;;
open Source_class_frame_compatibility;;
open Source_stored_group_relation;;
let SOURCE_SEED_READBACK_PARAMETER_VALUES = prove
 (`!S cval env phi ctx holes name us ds np dt target.
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)ds /\
   ALL(\e. source_fvarRange e<=source_hiAt ctx 0 /\ source_bvarBound e=0)
    (source_keyArgs(FST(source_nestSeedOf ctx holes name us ds np))) ==>
   MAP(\a. interp S cval env(source_readAt(source_hiAt ctx 0)a)phi
     (source_posReadback S cval env phi ctx[]dt target))
    (source_keyArgs(FST(source_nestSeedOf ctx holes name us ds np)))=
   MAP(\a. interp S cval env(source_readAt dt a)phi target)ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESTORED_PARAMETER_VALUES THEN
  EXISTS_TAC `source_nestHoleImg ctx[]` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SOURCE_POS_READBACK;LENGTH] THEN MATCH_MP_TAC SOURCE_READBACK_PARTIAL_IMAGES THEN
    ASM_MESON_TAC[SOURCE_ROOT_HOLE_IMG_BVAR_CLOSED];
    MATCH_MP_TAC SOURCE_SEED_RESTORED_ARGUMENTS THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_SEED_FRAME_SAME_PARAMETERS = prove
 (`!S cval env phi ctx holes name us ds np dt target D base.
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)ds /\
   ALL(\e. source_fvarRange e<=source_hiAt ctx 0 /\ source_bvarBound e=0)
    (source_keyArgs(FST(source_nestSeedOf ctx holes name us ds np))) /\
   LENGTH ds=LENGTH(source_lfpParams D) ==>
   source_lfpSameParameters D
    (source_consValues(MAP(\a. interp S cval env(source_readAt dt a)phi target)ds)base)
    (source_groupKeyFrame S cval env phi(source_hiAt ctx 0)
      (source_keyArgs(FST(source_nestSeedOf ctx holes name us ds np)))
      (source_posReadback S cval env phi ctx[]dt target))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `holes:kexpr list`;`name:kname`;`us:klevel list`;`ds:kexpr list`;`np:num`;`dt:num`;`target:num->V`]
    SOURCE_SEED_READBACK_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS;SOURCE_GROUP_KEY_FRAME] THEN
  MAP_EVERY EXISTS_TAC[`MAP(\a. interp S cval env(source_readAt dt a)phi target)(ds:kexpr list)`;
    `base:num->V`;`source_dropFrame(source_hiAt ctx 0)(source_posReadback S cval env phi ctx[]dt target)`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP]);;
let source_seed_frame_compatibility_theorems=[
 "SOURCE_SEED_READBACK_PARAMETER_VALUES",SOURCE_SEED_READBACK_PARAMETER_VALUES;
 "SOURCE_SEED_FRAME_SAME_PARAMETERS",SOURCE_SEED_FRAME_SAME_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEED FRAME COMPATIBILITY VERIFIED] %s\n%!" name)source_seed_frame_compatibility_theorems;;
