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

let native_base32_exports = List.concat [
  List.map (fun (name,th) -> ("Level_compare." ^ name,th)) Level_compare.level_comparison_theorems;
  List.map (fun (name,th) -> ("Level_zeroness." ^ name,th)) Level_zeroness.level_zeroness_theorems;
  List.map (fun (name,th) -> ("Source_literals." ^ name,th)) Source_literals.source_literals_theorems;
  List.map (fun (name,th) -> ("Source_syntax." ^ name,th)) Source_syntax.source_syntax_theorems;
  List.map (fun (name,th) -> ("Source_list_inst." ^ name,th)) Source_list_inst.source_list_inst_theorems;
  List.map (fun (name,th) -> ("Source_frame." ^ name,th)) Source_frame.source_frame_theorems;
  List.map (fun (name,th) -> ("Spine_model." ^ name,th)) Spine_model.spine_model_theorems;
  List.map (fun (name,th) -> ("Source_parameters." ^ name,th)) Source_parameters.source_parameters_theorems;
  List.map (fun (name,th) -> ("Graded_context." ^ name,th)) Graded_context.graded_context_theorems;
  List.map (fun (name,th) -> ("Source_context." ^ name,th)) Source_context.source_context_theorems;
  List.map (fun (name,th) -> ("Graded_kernel." ^ name,th)) Graded_kernel.graded_kernel_theorems;
  List.map (fun (name,th) -> ("Graded_eta." ^ name,th)) Graded_eta.graded_eta_theorems;
  List.map (fun (name,th) -> ("Io_grade." ^ name,th)) Io_grade.io_grade_theorems;
  List.map (fun (name,th) -> ("Source_claims." ^ name,th)) Source_claims.source_claims_theorems;
  List.map (fun (name,th) -> ("Source_constants." ^ name,th)) Source_constants.source_constants_theorems;
  List.map (fun (name,th) -> ("Source_io." ^ name,th)) Source_io.source_io_theorems;
  List.map (fun (name,th) -> ("Source_io_app." ^ name,th)) Source_io_app.source_io_app_theorems;
  List.map (fun (name,th) -> ("Source_io_let." ^ name,th)) Source_io_let.source_io_let_theorems;
  List.map (fun (name,th) -> ("Source_inference." ^ name,th)) Source_inference.source_inference_theorems;
  List.map (fun (name,th) -> ("Source_literal_sound." ^ name,th)) Source_literal_sound.source_literal_sound_theorems;
  List.map (fun (name,th) -> ("Source_full." ^ name,th)) Source_full.source_full_theorems;
  List.map (fun (name,th) -> ("Source_reduction." ^ name,th)) Source_reduction.source_reduction_theorems;
  List.map (fun (name,th) -> ("Source_io_pi." ^ name,th)) Source_io_pi.source_io_pi_theorems;
  List.map (fun (name,th) -> ("Source_delta." ^ name,th)) Source_delta.source_delta_theorems;
  List.map (fun (name,th) -> ("Source_literal_ops." ^ name,th)) Source_literal_ops.source_literal_ops_theorems;
  List.map (fun (name,th) -> ("Source_defeq." ^ name,th)) Source_defeq.source_defeq_theorems;
  List.map (fun (name,th) -> ("Source_lambda." ^ name,th)) Source_lambda.source_lambda_theorems;
  List.map (fun (name,th) -> ("Source_binder." ^ name,th)) Source_binder.source_binder_theorems;
  List.map (fun (name,th) -> ("Source_quick." ^ name,th)) Source_quick.source_quick_audit;
  List.map (fun (name,th) -> ("Source_eta." ^ name,th)) Source_eta.source_eta_theorems;
  List.map (fun (name,th) -> ("Source_prop_point." ^ name,th)) Source_prop_point.source_prop_point_theorems;
  List.map (fun (name,th) -> ("Source_proof_irrel." ^ name,th)) Source_proof_irrel.source_proof_irrel_theorems;
 ]
let () =
  let exports = native_base32_exports in
  if List.length exports <> 440 then failwith "NATIVE BASE32: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 440
  then failwith "NATIVE BASE32: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] then failwith ("NATIVE BASE32: open hypotheses " ^ name);
    Printf.printf "[NATIVE BASE32 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE BASE32 EXPORT AUDIT PASS] closed_exports=440 exactly_three_source_axioms=true\n%!"
