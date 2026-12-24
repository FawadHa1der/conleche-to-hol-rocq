(* End-to-end upstream byte-template False-rejection capstones in HOL Light
   (`ConLeche/Accepts.lean` and `ConLeche/MainTheorem.lean`).

   Establishes False-theorem rejection from the verbatim 4-line UTF-8 template
   `upstreamJsonWithTheoremFalse` across ALL THREE unrestricted HOL Light
   ConLeche pipelines under `SetTheoryCore` and exact 3 standard HOL axioms:
   - `source_verifiedBytePipeline` (pure fold),
   - `source_splitVerifiedBytes` (two-phase split reference), and
   - `source_actualCachedRunBytes` (actual two-phase cached checker). *)
open Con_leche;;
open Checker_foundation;;
open Source_json_false_bridge;;
open Source_container_history_bytes;;
open Source_split_sound;;
open Source_actual_cached_sound;;

let SOURCE_VERIFIED_BYTES_UPSTREAM_NO_FALSE_FROM_CORE = prove
 (`!C pins chunks.
     SetTheoryCore(C:V set_core) /\ upstreamJsonWithTheoremFalse chunks ==>
     ?err. source_verifiedBytePipeline pins chunks = INL err`,
  REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `source_verifiedBytePipeline pins chunks`(cases "sum")) THENL
   [EXISTS_TAC `a:source_byte_failure` THEN REFL_TAC;
    ASM_MESON_TAC[UPSTREAM_JSON_FALSE_IMP_FULL_CHUNKS; SOURCE_CONTAINER_VERIFIED_BYTES_FALSE_FROM_CORE]]);;

let SOURCE_SPLIT_BYTES_UPSTREAM_NO_FALSE_FROM_CORE = prove
 (`!C pins chunks.
     SetTheoryCore(C:V set_core) /\ upstreamJsonWithTheoremFalse chunks ==>
     ?err. source_splitVerifiedBytes pins chunks = INL err`,
  REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `source_splitVerifiedBytes pins chunks`(cases "sum")) THENL
   [EXISTS_TAC `a:source_split_byte_failure` THEN REFL_TAC;
    ASM_MESON_TAC[UPSTREAM_JSON_FALSE_IMP_FULL_CHUNKS; SOURCE_SPLIT_VERIFIED_BYTES_FALSE_FROM_CORE]]);;

let SOURCE_ACTUAL_CACHED_BYTES_UPSTREAM_NO_FALSE_FROM_CORE = prove
 (`!C fuel mode exclusive key pins chunks.
     SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
     upstreamJsonWithTheoremFalse chunks ==>
     ?err. source_actualCachedRunBytes fuel mode exclusive key pins chunks = INL err`,
  MESON_TAC[UPSTREAM_JSON_FALSE_IMP_FULL_CHUNKS; SOURCE_ACTUAL_CACHED_BYTES_REJECTS_FALSE_FROM_CORE]);;

let source_json_false_theorems = [
  "SOURCE_VERIFIED_BYTES_UPSTREAM_NO_FALSE_FROM_CORE", SOURCE_VERIFIED_BYTES_UPSTREAM_NO_FALSE_FROM_CORE;
  "SOURCE_SPLIT_BYTES_UPSTREAM_NO_FALSE_FROM_CORE", SOURCE_SPLIT_BYTES_UPSTREAM_NO_FALSE_FROM_CORE;
  "SOURCE_ACTUAL_CACHED_BYTES_UPSTREAM_NO_FALSE_FROM_CORE", SOURCE_ACTUAL_CACHED_BYTES_UPSTREAM_NO_FALSE_FROM_CORE];;

let () =
  assert (List.length (axioms()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed theorem " ^ name);
    Printf.printf "[SOURCE JSON FALSE VERIFIED] %s\n%!" name)
    source_json_false_theorems;;
