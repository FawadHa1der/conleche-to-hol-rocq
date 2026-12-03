(* The source two-phase reference reaches the same foundation/model
   endpoint through derived trace refinement. This does not identify the
   executable cached core with the pure supplied source operations. *)
open Con_leche;;
open Checker_foundation;;
open Source_lambda;;
open Source_knot;;
open Source_byte_pipeline;;
open Source_container_history_initial;;
open Source_container_history_bytes;;
open Source_split_bytes;;
open Source_split_refinement;;
let SOURCE_SPLIT_INITIAL_MODEL_FROM_CORE = prove
 (`!C mode pins ds out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_splitCheckDecls(source_core mode)pins ds=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_SPLIT_FOLD_REFINEMENT;SOURCE_CONTAINER_INITIAL_MODEL_FROM_CORE]);;
let SOURCE_SPLIT_BYTES_REFINEMENT = prove
 (`!r pins chunks out. source_splitRunBytes r pins chunks=INR out ==>
   source_runBytes r pins chunks=INR out`,
  REWRITE_TAC[SOURCE_SPLIT_BYTES_SUCCESS;SOURCE_BYTES_SUCCESS] THEN
  MESON_TAC[SOURCE_SPLIT_FOLD_REFINEMENT]);;
let SOURCE_SPLIT_VERIFIED_BYTES_REFINEMENT = prove
 (`!pins chunks out. source_splitVerifiedBytes pins chunks=INR out ==>
   source_verifiedBytePipeline pins chunks=INR out`,
  REWRITE_TAC[SOURCE_SPLIT_VERIFIED_BYTES;SOURCE_VERIFIED_BYTE_PIPELINE;
    SOURCE_PURE_BYTE_PIPELINE;GSYM SOURCE_CORE] THEN MESON_TAC[SOURCE_SPLIT_BYTES_REFINEMENT]);;
let SOURCE_SPLIT_VERIFIED_BYTES_MODEL_FROM_CORE = prove
 (`!C pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_splitVerifiedBytes pins chunks=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_SPLIT_VERIFIED_BYTES_REFINEMENT;SOURCE_CONTAINER_VERIFIED_BYTES_MODEL_FROM_CORE]);;
let SOURCE_SPLIT_VERIFIED_BYTES_FALSE_FROM_CORE = prove
 (`!C pins chunks out.
   SetTheoryCore(C:V set_core) /\ full_chunksHaveFalseRecords chunks ==>
   ~(source_splitVerifiedBytes pins chunks=INR out)`,
  MESON_TAC[SOURCE_SPLIT_VERIFIED_BYTES_REFINEMENT;SOURCE_CONTAINER_VERIFIED_BYTES_FALSE_FROM_CORE]);;
let source_split_sound_theorems=[
 "SOURCE_SPLIT_INITIAL_MODEL_FROM_CORE",SOURCE_SPLIT_INITIAL_MODEL_FROM_CORE;
 "SOURCE_SPLIT_BYTES_REFINEMENT",SOURCE_SPLIT_BYTES_REFINEMENT;
 "SOURCE_SPLIT_VERIFIED_BYTES_REFINEMENT",SOURCE_SPLIT_VERIFIED_BYTES_REFINEMENT;
 "SOURCE_SPLIT_VERIFIED_BYTES_MODEL_FROM_CORE",SOURCE_SPLIT_VERIFIED_BYTES_MODEL_FROM_CORE;
 "SOURCE_SPLIT_VERIFIED_BYTES_FALSE_FROM_CORE",SOURCE_SPLIT_VERIFIED_BYTES_FALSE_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT SOUNDNESS VERIFIED] %s\n%!" name)source_split_sound_theorems;;
