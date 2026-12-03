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

let native_promise_force_exports = List.concat [
  List.map (fun (name,th) -> ("Source_actual_promise_force." ^ name,th)) Source_actual_promise_force.source_actual_promise_force_theorems;
 ]
let native_promise_force_expected = [
  ("Source_actual_promise_force.SOURCE_FORCE_INITIAL_GOOD", "source_forceGood source_forceInitial");
  ("Source_actual_promise_force.SOURCE_FORCE_PROMISE_READ_STEP", "!pc before after k value.source_promiseGood before /\\ source_promiseStep pc before after /\\\n   source_promiseRead before k=SOME value ==> source_promiseRead after k=SOME value");
  ("Source_actual_promise_force.SOURCE_FORCE_STEP_GOOD", "!n sync command s out.source_forceGood s /\\ source_forceStep n sync command s out ==>\n   source_forceGood out");
  ("Source_actual_promise_force.SOURCE_FORCE_STEP_READ_STABLE", "!n sync command s out k value.source_forceGood s /\\ source_forceStep n sync command s out /\\\n   source_promiseRead(source_forcePromises s)k=SOME value ==>\n   source_promiseRead(source_forcePromises out)k=SOME value");
  ("Source_actual_promise_force.SOURCE_FORCE_RUN_GOOD", "!commands n sync s out.source_forceGood s /\\ source_forceRun n sync commands s out ==>\n   source_forceGood out /\\\n   (!k value.source_promiseRead(source_forcePromises s)k=SOME value ==>\n    source_promiseRead(source_forcePromises out)k=SOME value)");
  ("Source_actual_promise_force.SOURCE_FORCE_RETURN_READ", "!n sync s out actor k value.source_forceGood s /\\\n   source_forceStep n sync(SourceForceReturned actor k value)s out ==>\n   source_promiseRead(source_forcePromises s)k=SOME value");
  ("Source_actual_promise_force.SOURCE_FORCE_RETURN_FINAL", "!n sync s mid out actor k value rest.source_forceGood s /\\ k<n /\\\n   source_forceStep n sync(SourceForceReturned actor k value)s mid /\\\n   source_forceRun n sync rest mid out ==>\n   EL k(source_promiseSnapshot n(source_forcePromises out))=value");
  ("Source_actual_promise_force.SOURCE_FORCE_RETURN_TRACE", "!prefix n sync mid actor k value rest out.\n   source_forceRun n sync prefix source_forceInitial mid /\\ k<n /\\\n   source_forceRun n sync(CONS(SourceForceReturned actor k value)rest)mid out ==>\n   EL k(source_promiseSnapshot n(source_forcePromises out))=value");
  ("Source_actual_promise_force.SOURCE_FORCE_UNRESOLVED_NO_GET", "!n sync s out actor k value.source_promiseCells(source_forcePromises s)k=NONE ==>\n   ~source_forceStep n sync(SourceForceGet actor k value)s out");
  ("Source_actual_promise_force.SOURCE_FORCE_ABANDONED_GET", "!n sync s actor k.source_forceThreads s actor=SourceForceOwnerWait k /\\\n   source_promiseCells(source_forcePromises s)k=SOME NONE ==>\n   source_forceStep n sync(SourceForceGet actor k([],[]))s\n    (source_forceUpdate s actor(SourceForceMark k([],[])))");
  ("Source_actual_promise_force.SOURCE_FORCE_RUN_APPEND", "!xs ys n sync s out.source_forceRun n sync(APPEND xs ys)s out <=>\n   ?mid.source_forceRun n sync xs s mid /\\ source_forceRun n sync ys mid out");
]
let () =
  let exports = native_promise_force_exports in
  if List.length exports <> 11 then failwith "NATIVE PROMISE FORCE: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 11
  then failwith "NATIVE PROMISE FORCE: duplicate export name";
  if names <> List.map fst native_promise_force_expected
  then failwith "NATIVE PROMISE FORCE: unexpected export names/order";
  List.iter2 (fun (name,th) (expected_name,expected_text) ->
    if name <> expected_name || not (aconv (concl th) (parse_term expected_text))
    then failwith ("NATIVE PROMISE FORCE: unexpected theorem conclusion " ^ name))
    exports native_promise_force_expected;
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE PROMISE FORCE: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE PROMISE FORCE EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE PROMISE FORCE EXPORT AUDIT PASS] closed_exports=11 exactly_three_source_axioms=true\n%!"
