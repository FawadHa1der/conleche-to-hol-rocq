(* Exact freshly compiled source array; no proof construction or new axiom. *)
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

let native_promise_force_cache_exports = List.concat [
  List.map (fun (name,th) -> ("Source_actual_promise_force_cache." ^ name,th)) Source_actual_promise_force_cache.source_actual_promise_force_cache_theorems;
 ]
let native_promise_force_cache_expected = [
  ("Source_actual_promise_force_cache.SOURCE_FORCE_STEP_CACHE_RETAINS", "!n sync command s out k value.\n source_forceStep n sync command s out /\\ source_forceCache s k=SOME value ==>\n source_forceCache out k=SOME value");
  ("Source_actual_promise_force_cache.SOURCE_FORCE_RUN_CACHE_RETAINS", "!commands n sync s out k value.\n source_forceRun n sync commands s out /\\ source_forceCache s k=SOME value ==>\n source_forceCache out k=SOME value");
  ("Source_actual_promise_force_cache.SOURCE_FORCE_CACHE_TRACE_FINAL", "!prefix n sync before k value rest final.\n source_forceRun n sync prefix source_forceInitial before /\\\n source_forceCache before k=SOME value /\\ k<n /\\\n source_forceRun n sync rest before final ==>\n source_forceCache final k=SOME value /\\\n EL k(source_promiseSnapshot n(source_forcePromises final))=value");
]
let () =
  let exports = native_promise_force_cache_exports in
  if List.length exports <> 3 then failwith "NATIVE PROMISE FORCE CACHE: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 3
  then failwith "NATIVE PROMISE FORCE CACHE: duplicate export name";
  if names <> List.map fst native_promise_force_cache_expected
  then failwith "NATIVE PROMISE FORCE CACHE: unexpected export names/order";
  List.iter2 (fun (name,th) (expected_name,expected_text) ->
    if name <> expected_name || not (aconv (concl th) (parse_term expected_text))
    then failwith ("NATIVE PROMISE FORCE CACHE: unexpected theorem conclusion " ^ name))
    exports native_promise_force_cache_expected;
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE PROMISE FORCE CACHE: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE PROMISE FORCE CACHE EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE PROMISE FORCE CACHE EXPORT AUDIT PASS] closed_exports=3 exactly_three_source_axioms=true\n%!"
