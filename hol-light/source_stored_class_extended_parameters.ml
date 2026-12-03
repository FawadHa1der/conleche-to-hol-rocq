(* The concrete stored class parameter frame is unchanged by reading its
   actual expressions beneath later generated field and argument binders. *)
open Con_leche;;
open Source_generated_stored_maps;;
open Source_target_class_bounded_readings;;
open Source_recursive_frame_shift;;
open Source_ready_result_bounds;;
let SOURCE_STORED_CLASS_EXTENDED_PARAMETERS = prove
 (`!S cval env phi rho prefix g rd c fields.
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=LENGTH(source_genPrefix g))
    (source_majorArgs(source_storedClassMajor g rd c)) ==>
   source_storedClassParams S cval env phi rho prefix g rd c=
    source_consValues(MAP(\a. interp S cval env
     (source_readAt(LENGTH(source_genPrefix g)+LENGTH(fields:V list))a)phi
      (source_consValues fields(source_consValues prefix rho)))
     (source_majorArgs(source_storedClassMajor g rd c)))(\i. st_empty S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `LENGTH(source_genPrefix g)`;`LENGTH(fields:V list)`;
   `source_majorArgs(source_storedClassMajor g rd c)`;`source_consValues fields(source_consValues prefix rho)`]
   SOURCE_BOUNDED_LIST_READING_DROP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[SOURCE_DROP_FRAME_CONS;SOURCE_STORED_CLASS_PARAMS] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;
let SOURCE_READY_STORED_EXTENDED_PARAMETERS = prove
 (`!S cval env phi rho prefix g rd c fields. source_generationReady g ==>
   source_storedClassParams S cval env phi rho prefix g rd c=
    source_consValues(MAP(\a. interp S cval env
     (source_readAt(LENGTH(source_genPrefix g)+LENGTH(fields:V list))a)phi
      (source_consValues fields(source_consValues prefix rho)))
     (source_majorArgs(source_storedClassMajor g rd c)))(\i. st_empty S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STORED_CLASS_EXTENDED_PARAMETERS THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd c`]SOURCE_READY_CLASS_ARGUMENT_BOUNDS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;GSYM ALL_MEM] THEN MESON_TAC[]]);;
let source_stored_class_extended_parameters_theorems=[
 "SOURCE_STORED_CLASS_EXTENDED_PARAMETERS",SOURCE_STORED_CLASS_EXTENDED_PARAMETERS;
 "SOURCE_READY_STORED_EXTENDED_PARAMETERS",SOURCE_READY_STORED_EXTENDED_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CLASS EXTENDED PARAMETERS VERIFIED] %s\n%!" name)source_stored_class_extended_parameters_theorems;;
