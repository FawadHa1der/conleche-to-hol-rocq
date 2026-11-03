(* Exact outer weak-head loop: core normalization, then native acceleration,
   then one definition unfolding. Exhaustion has the source's error verdict. *)
open Con_leche;;
open Source_inference;;
open Source_native;;
open Source_delta;;
let SOURCE_WHNF_STEP = new_definition
 `source_whnfStep r env depth k e = source_bind (source_call_whnfcore r F env depth e) (\e1.
    source_bind (source_reduceNat r env depth e1) (\step. match step with SOME e2 -> k e2
      | NONE -> (match source_unfoldDefinition env e1 with SOME e2 -> k e2 | NONE -> INR e1)))`;;
let SOURCE_WHNF_LOOP = new_recursive_definition num_RECURSION
 `(!r env depth e. source_whnfLoop r env depth 0 e = source_fail SourceInternal SourceCoreWhnfLoopFuel) /\
  (!n r env depth e. source_whnfLoop r env depth (SUC n) e =
    source_whnfStep r env depth (source_whnfLoop r env depth n) e)`;;
let SOURCE_WHNF_LOOP_FUEL = new_definition `source_whnfLoopFuel = 2 EXP 62`;;
let SOURCE_WHNF_CORE_LOOP_FUEL = new_definition `source_whnfCoreLoopFuel = 2 EXP 62`;;
let SOURCE_WHNF_BODY = new_definition
 `source_whnfBody r env depth e = source_whnfLoop r env depth source_whnfLoopFuel e`;;
let SOURCE_WHNF_NATIVE_BEFORE_DELTA = prove
 (`!r env d k e e1 e2. source_call_whnfcore r F env d e = INR e1 /\ source_reduceNat r env d e1 = INR (SOME e2) ==>
    source_whnfStep r env d k e = k e2`, SIMP_TAC[SOURCE_WHNF_STEP; SOURCE_BIND_INR]);;
let SOURCE_WHNF_DELTA = prove
 (`!r env d k e e1 e2. source_call_whnfcore r F env d e = INR e1 /\ source_reduceNat r env d e1 = INR NONE /\
    source_unfoldDefinition env e1 = SOME e2 ==> source_whnfStep r env d k e = k e2`,
  SIMP_TAC[SOURCE_WHNF_STEP; SOURCE_BIND_INR]);;
let SOURCE_WHNF_STUCK = prove
 (`!r env d k e e1. source_call_whnfcore r F env d e = INR e1 /\ source_reduceNat r env d e1 = INR NONE /\
    source_unfoldDefinition env e1 = NONE ==> source_whnfStep r env d k e = INR e1`,
  SIMP_TAC[SOURCE_WHNF_STEP; SOURCE_BIND_INR]);;
let SOURCE_WHNF_ZERO_EXHAUSTS = prove
 (`!r env d e. source_whnfLoop r env d 0 e = source_fail SourceInternal SourceCoreWhnfLoopFuel`,
  REWRITE_TAC[SOURCE_WHNF_LOOP]);;
let SOURCE_WHNF_ZERO_NEVER_SUCCEEDS = prove
 (`!r env d e out. ~(source_whnfLoop r env d 0 e = INR out)`,
  REWRITE_TAC[SOURCE_WHNF_LOOP; SOURCE_FAIL; distinctness "sum"]);;
let source_whnf_loop_theorems = [
 "SOURCE_WHNF_NATIVE_BEFORE_DELTA",SOURCE_WHNF_NATIVE_BEFORE_DELTA;
 "SOURCE_WHNF_DELTA",SOURCE_WHNF_DELTA;
 "SOURCE_WHNF_STUCK",SOURCE_WHNF_STUCK;
 "SOURCE_WHNF_ZERO_EXHAUSTS",SOURCE_WHNF_ZERO_EXHAUSTS;
 "SOURCE_WHNF_ZERO_NEVER_SUCCEEDS",SOURCE_WHNF_ZERO_NEVER_SUCCEEDS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE WHNF LOOP VERIFIED] %s\n%!" name) source_whnf_loop_theorems;;
