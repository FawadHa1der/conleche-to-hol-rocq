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

let native_promise_protocol_exports = List.concat [
  List.map (fun (name,th) -> ("Source_actual_promise_protocol." ^ name,th)) Source_actual_promise_protocol.source_actual_promise_protocol_theorems;
 ]
let native_promise_protocol_expected = [
  ("Source_actual_promise_protocol.SOURCE_PROMISE_REPLACE_AT", "!(xs:num->A)k value.source_promiseReplace xs k value k=value");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_REPLACE_OTHER", "!(xs:num->A)k value j. ~(j=k) ==> source_promiseReplace xs k value j=xs j");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_INITIAL_GOOD", "source_promiseGood source_promiseInitial");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_OTHER_NOT_OWNER", "!s actor.source_promiseGood s /\\ source_promiseMutex s=SOME actor ==>\n   !other. ~(other=actor) ==> ~source_promiseOwns(source_promiseThreads s other)");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_QUIET", "!s actor phase.source_promiseGood s /\\ ~source_promiseOwns(source_promiseThreads s actor) /\\\n   ~source_promiseOwns phase /\\ (!k v. ~(phase=SourcePromisePublishing k v)) ==>\n   source_promiseGood(source_promiseUpdate s actor phase)");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_ACQUIRE", "!s actor phase.source_promiseGood s /\\ source_promiseMutex s=NONE /\\ source_promiseOwns phase /\\\n   (!k v.phase=SourcePromisePublishing k v ==> source_promiseCells s k=NONE) ==>\n   source_promiseGood(source_promiseChange s actor phase(source_promiseCells s)(SOME actor))");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_HELD", "!s actor phase cells.source_promiseGood s /\\ source_promiseMutex s=SOME actor /\\ source_promiseOwns phase /\\\n   (!k v.phase=SourcePromisePublishing k v ==> cells k=NONE) ==>\n   source_promiseGood(source_promiseChange s actor phase cells(source_promiseMutex s))");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_RELEASE", "!s actor.source_promiseGood s /\\ source_promiseMutex s=SOME actor ==>\n   source_promiseGood(source_promiseChange s actor SourcePromiseDone(source_promiseCells s)NONE)");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_INVOKE_GOOD", "!s actor k value out.source_promiseGood s /\\ source_promiseInvoke actor k value s=SOME out ==>\n   source_promiseGood out");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_TICK_GOOD", "!s actor out event.source_promiseGood s /\\ source_promiseTick actor s=SOME(out,event) ==>\n   source_promiseGood out");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_INVOKE_RETAINS", "!s actor k value out index prior.source_promiseInvoke actor k value s=SOME out /\\\n   source_promiseCells s index=SOME prior ==> source_promiseCells out index=SOME prior");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_TICK_RETAINS", "!s actor out event index prior.source_promiseGood s /\\ source_promiseTick actor s=SOME(out,event) /\\\n   source_promiseCells s index=SOME prior ==> source_promiseCells out index=SOME prior");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_STEP_GOOD", "!command before after.source_promiseGood before /\\ source_promiseStep command before after ==>\n   source_promiseGood after /\\\n   (!key value.source_promiseCells before key=SOME value ==> source_promiseCells after key=SOME value)");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_RUN_FIRST_WINS", "!commands before after.source_promiseGood before /\\ source_promiseRun commands before after ==>\n   source_promiseGood after /\\\n   (!key value.source_promiseCells before key=SOME value ==> source_promiseCells after key=SOME value)");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_READ_RESOLVED", "!s k value.source_promiseRead s k=SOME value <=>\n   ?stored.source_promiseCells s k=SOME stored /\\\n    value=(match stored with NONE -> ([],[]) | SOME result -> result)");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_READ_STABLE", "!commands before after k value.source_promiseGood before /\\ source_promiseRun commands before after /\\\n   source_promiseRead before k=SOME value ==> source_promiseRead after k=SOME value");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_READ_FINAL", "!commands n before after k value.source_promiseGood before /\\\n   source_promiseRun commands before after /\\ k<n /\\ source_promiseRead before k=SOME value ==>\n   EL k(source_promiseSnapshot n after)=value");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_PUBLISHED_FIRST", "!s actor out k value.source_promiseGood s /\\\n   source_promiseTick actor s=SOME(out,SourcePromisePublished k value) ==>\n   source_promiseCells s k=NONE /\\ source_promiseCells out k=SOME value /\\\n   (!j. ~(j=k) ==> source_promiseCells out j=source_promiseCells s j)");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_DRIVE_HISTORY", "!ticks actor before after.source_promiseDrive ticks actor before=SOME after ==>\n   ?commands.source_promiseRun commands before after");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_CALL_HISTORY", "!actor k value before after.source_promiseCall actor k value before=SOME after ==>\n   ?commands.source_promiseRun commands before after");
  ("Source_actual_promise_protocol.SOURCE_PROMISE_CALL_COMPLETE", "!s actor k value.source_promiseMutex s=NONE /\\\n   (source_promiseThreads s actor=SourcePromiseIdle \\/ source_promiseThreads s actor=SourcePromiseDone) ==>\n   ?out.source_promiseCall actor k value s=SOME out /\\\n    source_promiseCells out k=source_promiseFirst(source_promiseCells s k)value /\\\n    source_promiseMutex out=NONE /\\ source_promiseThreads out actor=SourcePromiseDone /\\\n    (!j. ~(j=k) ==> source_promiseCells out j=source_promiseCells s j)");
]
let () =
  let exports = native_promise_protocol_exports in
  if List.length exports <> 21 then failwith "NATIVE PROMISE PROTOCOL: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 21
  then failwith "NATIVE PROMISE PROTOCOL: duplicate export name";
  if names <> List.map fst native_promise_protocol_expected
  then failwith "NATIVE PROMISE PROTOCOL: unexpected export names/order";
  List.iter2 (fun (name,th) (expected_name,expected_text) ->
    if name <> expected_name || not (aconv (concl th) (parse_term expected_text))
    then failwith ("NATIVE PROMISE PROTOCOL: unexpected theorem conclusion " ^ name))
    exports native_promise_protocol_expected;
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE PROMISE PROTOCOL: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE PROMISE PROTOCOL EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE PROMISE PROTOCOL EXPORT AUDIT PASS] closed_exports=21 exactly_three_source_axioms=true\n%!"
