(* Exact ordered exports and conclusions copied from byte-pinned source quotations.
   parse_term reconstructs only expected terms; this auditor constructs no proofs. *)
open Hol_fast
let expected_exports = [
  ("SOURCE_RESULT_REFINES_REFL", "!left:source_error+A. source_resultRefines left left");
  ("SOURCE_RESULT_REFINES_TRANS", "!left middle right:source_error+A.\n   source_resultRefines left middle /\\ source_resultRefines middle right ==>\n   source_resultRefines left right");
  ("SOURCE_RESULT_REFINES_THROW", "!err:source_error. !right:source_error+A. source_resultRefines(INL err)right");
  ("SOURCE_RESULT_REFINES_BIND", "!left right:source_error+A. !f g:A->source_error+B.\n   source_resultRefines left right /\\\n   (!value. source_resultRefines(f value)(g value)) ==>\n   source_resultRefines(source_bind left f)(source_bind right g)");
  ("SOURCE_RESULT_REFINES_IF", "!condition:bool. !left right other other':source_error+A.\n   (condition ==> source_resultRefines left right) /\\\n   (~condition ==> source_resultRefines other other') ==>\n   source_resultRefines(if condition then left else other)(if condition then right else other')");
  ("SOURCE_CALLS_REFINES_REFL", "!env r. source_callsRefines env r r");
  ("SOURCE_CALLS_REFINES_TRANS", "!env r s t. source_callsRefines env r s /\\ source_callsRefines env s t ==>\n   source_callsRefines env r t");
  ("SOURCE_CALLS_REFINES_IO", "!env left right. source_callsRefines env left right ==>\n   source_callsRefines env(source_ioView left)(source_ioView right)");
  ("SOURCE_ENSURE_SORT_REFINES", "!env left right d e. source_callsRefines env left right ==>\n   source_resultRefines(source_ensureSort left env d e)(source_ensureSort right env d e)");
  ("SOURCE_DEFEQ_ARG_REFINES", "!env left right d a ta ty. source_callsRefines env left right ==>\n   source_resultRefines(source_defeqArg left env d a ta ty)(source_defeqArg right env d a ta ty)")
]
let actual_exports = Source_success_refinement.source_success_refinement_theorems
let encode tm = Native_foundation_export_audit.native_export_hex
  (Native_foundation_export_audit.native_export_term tm)
let () =
  if List.map fst actual_exports <> List.map fst expected_exports ||
     List.length actual_exports <> 10
  then failwith "DYNAMIC RESTORE STAGE1: wrong ordered export set";
  List.iter2 (fun (name,th) (_,quoted) ->
    let expected = parse_term quoted in
    if hyp th <> [] || frees (concl th) <> [] || frees expected <> [] ||
       not (aconv expected (concl th))
    then failwith ("DYNAMIC RESTORE STAGE1: wrong or nonclosed theorem " ^ name);
    Printf.printf "[DYNAMIC RESTORE STAGE1 EXPECTED] %s %s\n%!" name (encode expected);
    Printf.printf "[DYNAMIC RESTORE STAGE1 EXPORT] %s %s\n%!" name (encode (concl th)))
    actual_exports expected_exports;
  Native_dynamic_restore_stage1_prestate.check_closed_state ();
  let prior = Native_dynamic_restore_stage1_prestate.before_definitions in
  let current = definitions () in
  if List.length current <> List.length prior + 2 ||
     not (List.for_all (fun th -> List.exists (fun now -> aconv (concl th) (concl now)) current) prior)
  then failwith "DYNAMIC RESTORE STAGE1: unexpected definition delta";
  let old_rewrites = Native_dynamic_restore_stage1_prestate.before_rewrites in
  if List.length (basic_rewrites ()) <> List.length old_rewrites ||
     not (List.for_all2 (fun a b -> aconv (concl a) (concl b)) old_rewrites (basic_rewrites ()))
  then failwith "DYNAMIC RESTORE STAGE1: changed basic rewrites";
  Printf.printf "[DYNAMIC RESTORE STAGE1 EXPORT AUDIT PASS] closed_exports=10 exactly_three_source_axioms=true new_definitions=2\n%!"
