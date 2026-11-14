(* Closing a raw Pi telescope keeps each domain at its own binder depth.
   This exposes the source telescope without inverting semantic Pi values. *)
open Con_leche;;
open Source_constructor_reading_parts;;
let SOURCE_CLOSED_FIELDS = new_recursive_definition list_RECURSION
 `(!d k. source_closedFields d k []=[]) /\
  (!A fs d k. source_closedFields d k(CONS A fs)=
   CONS(source_closeN d k A)(source_closedFields d(SUC k)fs))`;;
let SOURCE_CLOSED_FIELDS_LENGTH = prove
 (`!fs d k. LENGTH(source_closedFields d k fs)=LENGTH fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CLOSED_FIELDS;LENGTH]);;
let SOURCE_CLOSE_MK_PIS = prove
 (`!fs d k body. source_closeN d k(source_mkPis fs body)=
   source_mkPis(source_closedFields d k fs)(source_closeN d(k+LENGTH fs)body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_CLOSEN;SOURCE_CLOSED_FIELDS;LENGTH;ADD_CLAUSES]);;
let SOURCE_REPLACE_APPS_MK_PIS = prove
 (`!fs f b n body. source_replaceApps f b n(source_mkPis fs body)=
   source_mkPis(MAP(source_replaceApps f b n)fs)(source_replaceApps f b n body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_REPLACE_APPS;MAP]);;
let SOURCE_ERASE_MK_PIS = prove
 (`!fs body. source_eraseFVarTys(source_mkPis fs body)=
   source_mkPis(MAP source_eraseFVarTys fs)(source_eraseFVarTys body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_MK_PIS;MAP;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS]);;
let SOURCE_READ_CTOR_MK_PIS = prove
 (`!fs d body. source_readCtorFields d(LENGTH fs)(source_mkPis fs body)=source_closedFields d 0 fs`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL[`d:num`;`LENGTH(fs:kexpr list)`;`source_mkPis fs body`;
   `source_closedFields d 0 fs`;`source_closeN d(LENGTH(fs:kexpr list))body`]SOURCE_READ_CTOR_EXACT) THEN
  REWRITE_TAC[SOURCE_CLOSED_FIELDS_LENGTH;SOURCE_READ_AT;SOURCE_CLOSE_MK_PIS;ADD_CLAUSES] THEN MESON_TAC[]);;
let SOURCE_CLOSED_FIELDS_ERASE = prove
 (`!fs d k. source_closedFields d k(MAP source_eraseFVarTys fs)=source_closedFields d k fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_ERASE_CLOSEN]);;
let source_closed_field_telescope_theorems=[
 "SOURCE_CLOSED_FIELDS_LENGTH",SOURCE_CLOSED_FIELDS_LENGTH;
 "SOURCE_CLOSE_MK_PIS",SOURCE_CLOSE_MK_PIS;
 "SOURCE_REPLACE_APPS_MK_PIS",SOURCE_REPLACE_APPS_MK_PIS;
 "SOURCE_ERASE_MK_PIS",SOURCE_ERASE_MK_PIS;
 "SOURCE_READ_CTOR_MK_PIS",SOURCE_READ_CTOR_MK_PIS;
 "SOURCE_CLOSED_FIELDS_ERASE",SOURCE_CLOSED_FIELDS_ERASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLOSED FIELD TELESCOPE VERIFIED] %s\n%!" name)source_closed_field_telescope_theorems;;
