(* Every successful actual byte pipeline has scoped projection bodies. *)
open Con_leche;;
open Source_table_scope;;
open Source_full_scope;;
open Source_full_table_names;;
open Source_byte_pipeline;;
let SOURCE_BYTE_STREAM_PROJECTION_SCOPE = prove
 (`!pre r pins chunks out. source_runByteStream pre r pins chunks=INR out ==>
   source_projectionScoped(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_BYTE_STREAM_SUCCESS] THEN MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_SCOPE]);;
let SOURCE_BYTES_PROJECTION_SCOPE = prove
 (`!r pins chunks out. source_runBytes r pins chunks=INR out ==>
   source_projectionScoped(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_BYTES_SUCCESS] THEN MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_SCOPE]);;
let SOURCE_BYTE_STREAM_PROJECTION_NAMES = prove
 (`!pre r pins chunks out. source_runByteStream pre r pins chunks=INR out ==>
   source_projectionNames(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_BYTE_STREAM_SUCCESS] THEN MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_NAMES]);;
let SOURCE_BYTES_PROJECTION_NAMES = prove
 (`!r pins chunks out. source_runBytes r pins chunks=INR out ==>
   source_projectionNames(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_BYTES_SUCCESS] THEN MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_NAMES]);;
let source_byte_scope_theorems = [
 "SOURCE_BYTE_STREAM_PROJECTION_SCOPE",SOURCE_BYTE_STREAM_PROJECTION_SCOPE;
 "SOURCE_BYTES_PROJECTION_SCOPE",SOURCE_BYTES_PROJECTION_SCOPE;
 "SOURCE_BYTE_STREAM_PROJECTION_NAMES",SOURCE_BYTE_STREAM_PROJECTION_NAMES;
 "SOURCE_BYTES_PROJECTION_NAMES",SOURCE_BYTES_PROJECTION_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BYTE SCOPE VERIFIED] %s\n%!" name)source_byte_scope_theorems;;
