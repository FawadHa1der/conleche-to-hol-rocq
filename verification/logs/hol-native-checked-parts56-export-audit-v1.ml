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

let native_checked_parts56_exports = List.concat [
  List.map (fun (name,th) -> ("Source_block_constructors." ^ name,th)) Source_block_constructors.source_block_constructors_theorems;
  List.map (fun (name,th) -> ("Source_ctor_return_guards." ^ name,th)) Source_ctor_return_guards.source_ctor_return_guards_theorems;
  List.map (fun (name,th) -> ("Source_block_metadata." ^ name,th)) Source_block_metadata.source_block_metadata_theorems;
  List.map (fun (name,th) -> ("Source_block_formers." ^ name,th)) Source_block_formers.source_block_formers_theorems;
  List.map (fun (name,th) -> ("Source_former_parameters." ^ name,th)) Source_former_parameters.source_former_parameters_theorems;
  List.map (fun (name,th) -> ("Source_field_sort_runs." ^ name,th)) Source_field_sort_runs.source_field_sort_runs_theorems;
  List.map (fun (name,th) -> ("Source_field_checked." ^ name,th)) Source_field_checked.source_field_checked_theorems;
  List.map (fun (name,th) -> ("Source_level_support." ^ name,th)) Source_level_support.source_level_support_theorems;
  List.map (fun (name,th) -> ("Source_prop_opening." ^ name,th)) Source_prop_opening.source_prop_opening_theorems;
  List.map (fun (name,th) -> ("Source_type_head." ^ name,th)) Source_type_head.source_type_head_theorems;
  List.map (fun (name,th) -> ("Source_prop_binder." ^ name,th)) Source_prop_binder.source_prop_binder_theorems;
  List.map (fun (name,th) -> ("Source_type_sort." ^ name,th)) Source_type_sort.source_type_sort_theorems;
  List.map (fun (name,th) -> ("Source_fast_head." ^ name,th)) Source_fast_head.source_fast_head_theorems;
  List.map (fun (name,th) -> ("Source_fast_point." ^ name,th)) Source_fast_point.source_fast_point_theorems;
  List.map (fun (name,th) -> ("Source_semantic_services." ^ name,th)) Source_semantic_services.source_semantic_services_theorems;
  List.map (fun (name,th) -> ("Source_knot_sound." ^ name,th)) Source_knot_sound.source_knot_sound_theorems;
  List.map (fun (name,th) -> ("Source_declaration_semantics." ^ name,th)) Source_declaration_semantics.source_declaration_semantics_theorems;
  List.map (fun (name,th) -> ("Source_former_checked." ^ name,th)) Source_former_checked.source_former_checked_theorems;
  List.map (fun (name,th) -> ("Source_hole_frames." ^ name,th)) Source_hole_frames.source_hole_frames_theorems;
  List.map (fun (name,th) -> ("Source_hole_spines." ^ name,th)) Source_hole_spines.source_hole_spines_theorems;
  List.map (fun (name,th) -> ("Source_hole_closing." ^ name,th)) Source_hole_closing.source_hole_closing_theorems;
  List.map (fun (name,th) -> ("Source_tuple_values." ^ name,th)) Source_tuple_values.source_tuple_values_theorems;
  List.map (fun (name,th) -> ("Source_field_towers." ^ name,th)) Source_field_towers.source_field_towers_theorems;
  List.map (fun (name,th) -> ("Source_guarded_towers." ^ name,th)) Source_guarded_towers.source_guarded_towers_theorems;
  List.map (fun (name,th) -> ("Source_ctor_sums." ^ name,th)) Source_ctor_sums.source_ctor_sums_theorems;
  List.map (fun (name,th) -> ("Source_guarded_types." ^ name,th)) Source_guarded_types.source_guarded_types_theorems;
  List.map (fun (name,th) -> ("Source_ctor_levels." ^ name,th)) Source_ctor_levels.source_ctor_levels_theorems;
  List.map (fun (name,th) -> ("Source_ctor_operator." ^ name,th)) Source_ctor_operator.source_ctor_operator_theorems;
  List.map (fun (name,th) -> ("Source_ctor_access." ^ name,th)) Source_ctor_access.source_ctor_access_theorems;
  List.map (fun (name,th) -> ("Source_nonrecursive_fields." ^ name,th)) Source_nonrecursive_fields.source_nonrecursive_fields_theorems;
  List.map (fun (name,th) -> ("Source_hole_telescope." ^ name,th)) Source_hole_telescope.source_hole_telescope_theorems;
  List.map (fun (name,th) -> ("Source_parameter_context_type." ^ name,th)) Source_parameter_context_type.source_parameter_context_type_theorems;
  List.map (fun (name,th) -> ("Source_parameter_domain." ^ name,th)) Source_parameter_domain.source_parameter_domain_theorems;
  List.map (fun (name,th) -> ("Source_parameter_comparison." ^ name,th)) Source_parameter_comparison.source_parameter_comparison_theorems;
  List.map (fun (name,th) -> ("Source_hole_values." ^ name,th)) Source_hole_values.source_hole_values_theorems;
  List.map (fun (name,th) -> ("Source_nest_fields." ^ name,th)) Source_nest_fields.source_nest_fields_theorems;
  List.map (fun (name,th) -> ("Source_nest_frames." ^ name,th)) Source_nest_frames.source_nest_frames_theorems;
  List.map (fun (name,th) -> ("Source_nest_walk." ^ name,th)) Source_nest_walk.source_nest_walk_theorems;
  List.map (fun (name,th) -> ("Source_positivity_output." ^ name,th)) Source_positivity_output.source_positivity_output_theorems;
  List.map (fun (name,th) -> ("Source_ordinary_positivity." ^ name,th)) Source_ordinary_positivity.source_ordinary_positivity_theorems;
  List.map (fun (name,th) -> ("Source_ordinary_walk." ^ name,th)) Source_ordinary_walk.source_ordinary_walk_theorems;
  List.map (fun (name,th) -> ("Source_ordinary_fields." ^ name,th)) Source_ordinary_fields.source_ordinary_fields_theorems;
  List.map (fun (name,th) -> ("Source_ordinary_read." ^ name,th)) Source_ordinary_read.source_ordinary_read_theorems;
  List.map (fun (name,th) -> ("Source_positivity_frames." ^ name,th)) Source_positivity_frames.source_positivity_frames_theorems;
  List.map (fun (name,th) -> ("Source_field_frames." ^ name,th)) Source_field_frames.source_field_frames_theorems;
  List.map (fun (name,th) -> ("Source_telescope_read." ^ name,th)) Source_telescope_read.source_telescope_read_theorems;
  List.map (fun (name,th) -> ("Source_type_reduction." ^ name,th)) Source_type_reduction.source_type_reduction_theorems;
  List.map (fun (name,th) -> ("Source_positivity_red." ^ name,th)) Source_positivity_red.source_positivity_red_theorems;
  List.map (fun (name,th) -> ("Source_type_context." ^ name,th)) Source_type_context.source_type_context_theorems;
  List.map (fun (name,th) -> ("Source_normal_telescope." ^ name,th)) Source_normal_telescope.source_normal_telescope_theorems;
  List.map (fun (name,th) -> ("Source_open_fields." ^ name,th)) Source_open_fields.source_open_fields_theorems;
  List.map (fun (name,th) -> ("Source_reopened_fields." ^ name,th)) Source_reopened_fields.source_reopened_fields_theorems;
  List.map (fun (name,th) -> ("Source_parameter_context." ^ name,th)) Source_parameter_context.source_parameter_context_theorems;
  List.map (fun (name,th) -> ("Source_parameter_agreement." ^ name,th)) Source_parameter_agreement.source_parameter_agreement_theorems;
  List.map (fun (name,th) -> ("Source_accepted_parameters." ^ name,th)) Source_accepted_parameters.source_accepted_parameters_theorems;
  List.map (fun (name,th) -> ("Source_ctor_parameter_fit." ^ name,th)) Source_ctor_parameter_fit.source_ctor_parameter_fit_theorems;
 ]
let () =
  let exports = native_checked_parts56_exports in
  if List.length exports <> 250 then failwith "NATIVE CHECKED PARTS56: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 250
  then failwith "NATIVE CHECKED PARTS56: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE CHECKED PARTS56: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE CHECKED PARTS56 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE CHECKED PARTS56 EXPORT AUDIT PASS] closed_exports=250 exactly_three_source_axioms=true\n%!"
