(* Supported raw domains retain their dependent, domain-by-domain equality
   when the actual named-value environment grows. *)
open Con_leche;;
open Source_field_reading_equality;;
open Source_resolution_fields;;
let SOURCE_RESOLVED_FIELDS_EQUAL = prove
 (`!fs gs S cval env next out phi rho.
   source_retainedNames cval env next out /\
   ALL(source_constsResolve env)fs /\ ALL(source_constsResolve env)gs ==>
   (source_fieldsEqual S next out phi rho fs gs <=> source_fieldsEqual S cval env phi rho fs gs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_FIELDS_EQUAL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `gs:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_FIELDS_EQUAL_NIL;distinctness "list";ALL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_FIELDS_EQUAL_CONS;SOURCE_RESOLVED_INTERP]);;
let source_field_reading_transfer_theorems=[
 "SOURCE_RESOLVED_FIELDS_EQUAL",SOURCE_RESOLVED_FIELDS_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD READING TRANSFER VERIFIED] %s\n%!" name)source_field_reading_transfer_theorems;;
