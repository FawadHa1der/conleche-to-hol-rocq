(* Exact original source arrays; no proof construction or new axiom. *)
open Hol_fast

let native_session_check_closed_state () =
  let actual = axioms () in
  if List.length actual <> 3 ||
     not (List.for_all (fun th -> hyp th = []) actual) ||
     not (List.for_all
       (fun expected -> List.exists (fun th -> aconv expected (concl th)) actual)
       Native_core_audit.native_core_expected_axioms)
  then failwith "NATIVE SESSION: unexpected axiom set";
  if not (List.for_all (fun th -> hyp th = []) (definitions ())) ||
     not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))
  then failwith "NATIVE SESSION: open definition or basic rewrite"

let native_table21_exports = List.concat [
  List.map (fun (name,th) -> ("Source_bulk_syntax." ^ name,th)) Source_bulk_syntax.source_bulk_syntax_theorems;
  List.map (fun (name,th) -> ("Source_bulk_reading." ^ name,th)) Source_bulk_reading.source_bulk_reading_theorems;
  List.map (fun (name,th) -> ("Source_bulk_grading." ^ name,th)) Source_bulk_grading.source_bulk_grading_theorems;
  List.map (fun (name,th) -> ("Source_bulk_prefix." ^ name,th)) Source_bulk_prefix.source_bulk_prefix_theorems;
  List.map (fun (name,th) -> ("Source_projection_run." ^ name,th)) Source_projection_run.source_projection_run_theorems;
  List.map (fun (name,th) -> ("Source_projection_frames." ^ name,th)) Source_projection_frames.source_projection_frames_theorems;
  List.map (fun (name,th) -> ("Source_projection_reading." ^ name,th)) Source_projection_reading.source_projection_reading_theorems;
  List.map (fun (name,th) -> ("Source_projection_types." ^ name,th)) Source_projection_types.source_projection_types_theorems;
  List.map (fun (name,th) -> ("Source_projection_fields." ^ name,th)) Source_projection_fields.source_projection_fields_theorems;
  List.map (fun (name,th) -> ("Source_canon." ^ name,th)) Source_canon.source_canon_theorems;
  List.map (fun (name,th) -> ("Source_block_shape." ^ name,th)) Source_block_shape.source_block_shape_theorems;
  List.map (fun (name,th) -> ("Source_declaration_checks." ^ name,th)) Source_declaration_checks.source_declaration_checks_theorems;
  List.map (fun (name,th) -> ("Source_block_telescope." ^ name,th)) Source_block_telescope.source_block_telescope_theorems;
  List.map (fun (name,th) -> ("Source_nest_records." ^ name,th)) Source_nest_records.source_nest_records_theorems;
  List.map (fun (name,th) -> ("Source_nest_syntax." ^ name,th)) Source_nest_syntax.source_nest_syntax_theorems;
  List.map (fun (name,th) -> ("Source_nest_context." ^ name,th)) Source_nest_context.source_nest_context_theorems;
  List.map (fun (name,th) -> ("Source_table_records." ^ name,th)) Source_table_records.source_table_records_theorems;
  List.map (fun (name,th) -> ("Source_table_flatten." ^ name,th)) Source_table_flatten.source_table_flatten_theorems;
  List.map (fun (name,th) -> ("Source_table_field_laws." ^ name,th)) Source_table_field_laws.source_table_field_laws_theorems;
  List.map (fun (name,th) -> ("Source_table_graded_transfer." ^ name,th)) Source_table_graded_transfer.source_table_graded_transfer_theorems;
  List.map (fun (name,th) -> ("Source_table_type_laws." ^ name,th)) Source_table_type_laws.source_table_type_laws_theorems;
 ]
let () =
  let exports = native_table21_exports in
  if List.length exports <> 122 then failwith "NATIVE TABLE21: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 122
  then failwith "NATIVE TABLE21: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE TABLE21: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE TABLE21 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE TABLE21 EXPORT AUDIT PASS] closed_exports=122 exactly_three_source_axioms=true\n%!"
