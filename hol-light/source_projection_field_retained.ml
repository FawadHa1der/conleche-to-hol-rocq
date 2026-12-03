(* A retained constructor has the same semantic head in the recursor
   extension.  Its field equation therefore survives without rechecking
   the constructor or assuming the new projection table is typed. *)
open Con_leche;;
open Source_projection_types;;
open Source_table_field_laws;;
open Source_resolution_reading;;
let SOURCE_PROJECTION_HEAD_RETAINED = prove
 (`!S cval env next out phi n us.
   source_retainedNames cval env next out /\ source_resolved env n ==>
   source_projectionHead S next out phi n us=source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
  MATCH_MP_TAC SOURCE_RESOLVED_CONST_READING THEN ASM_REWRITE_TAC[]);;
let SOURCE_FIELD_ENTRY_RETAINED = prove
 (`!S cval env next out i entry.
   source_retainedNames cval env next out /\ source_resolved env(source_pe_ctor entry) ==>
   (source_fieldEntryLaw S next out i entry <=> source_fieldEntryLaw S cval env i entry)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_ENTRY_LAW] THEN
  ASM_SIMP_TAC[SOURCE_PROJECTION_HEAD_RETAINED]);;
let source_projection_field_retained_theorems=[
 "SOURCE_PROJECTION_HEAD_RETAINED",SOURCE_PROJECTION_HEAD_RETAINED;
 "SOURCE_FIELD_ENTRY_RETAINED",SOURCE_FIELD_ENTRY_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION FIELD RETAINED VERIFIED] %s\n%!" name)source_projection_field_retained_theorems;;
