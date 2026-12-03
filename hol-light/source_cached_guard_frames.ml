(* Frames needed by the memo insertion proof come from literal guards.
   The theorem arm deliberately obtains its value guard in phase B. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_defeq_body;;
open Source_inference;;
open Source_split_checks;;
open Source_cached_install_guards;;
let SOURCE_CACHED_PURE_HEADER_FRAME = prove
 (`!env cv unit. source_splitInstallHeader env cv=INR unit ==>
   !d. source_frame d(cv_type cv)`,
  MESON_TAC[SOURCE_SPLIT_HEADER_RUN;SOURCE_HAS_FVAR;SOURCE_CLOSED_FRAME]);;
let SOURCE_CACHED_PURE_VALUE_FRAME = prove
 (`!env cv value unit. source_splitInstallValue env cv value=INR unit ==>
   !d. source_frame d value`,
  MESON_TAC[SOURCE_SPLIT_VALUE_RUN;SOURCE_HAS_FVAR;SOURCE_CLOSED_FRAME]);;
let SOURCE_CACHED_HEADER_FRAME = prove
 (`!exclusive key fe env cv st unit next.
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedInstallHeader exclusive key fe cv st=INR(unit,next) ==>
   !d. source_frame d(cv_type cv)`,
  MESON_TAC[SOURCE_CACHED_HEADER_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_HEADER_FRAME]);;
let SOURCE_CACHED_VALUE_FRAME = prove
 (`!exclusive key fe env cv value st unit next.
   (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedInstallValue exclusive key fe cv value st=INR(unit,next) ==>
   !d. source_frame d value`,
  MESON_TAC[SOURCE_CACHED_VALUE_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_VALUE_FRAME]);;
let SOURCE_CACHED_THEOREM_PHASE_B_FRAME = prove
 (`!r env cv value unit.
   source_splitCheckGroup r env(SourceSplitGroup SourceSplitThm cv value)=INR unit ==>
   !d. source_frame d value`,
  MESON_TAC[SOURCE_SPLIT_GROUP_RUN;SOURCE_CACHED_PURE_VALUE_FRAME]);;
let SOURCE_CACHED_SPLIT_GROUP_INPUT_FRAMES = prove
 (`!r env kind cv value unit.
   source_splitInstallHeader env cv=INR T /\
   (~(kind=SourceSplitThm) ==> source_splitInstallValue env cv value=INR T) /\
   source_splitCheckGroup r env(SourceSplitGroup kind cv value)=INR unit ==>
   !d. source_frame d(cv_type cv) /\ source_frame d value`,
  MESON_TAC[SOURCE_SPLIT_GROUP_RUN;SOURCE_CACHED_PURE_HEADER_FRAME;SOURCE_CACHED_PURE_VALUE_FRAME]);;
let source_cached_guard_frames_theorems=[
 "SOURCE_CACHED_PURE_HEADER_FRAME",SOURCE_CACHED_PURE_HEADER_FRAME;
 "SOURCE_CACHED_PURE_VALUE_FRAME",SOURCE_CACHED_PURE_VALUE_FRAME;
 "SOURCE_CACHED_HEADER_FRAME",SOURCE_CACHED_HEADER_FRAME;
 "SOURCE_CACHED_VALUE_FRAME",SOURCE_CACHED_VALUE_FRAME;
 "SOURCE_CACHED_THEOREM_PHASE_B_FRAME",SOURCE_CACHED_THEOREM_PHASE_B_FRAME;
 "SOURCE_CACHED_SPLIT_GROUP_INPUT_FRAMES",SOURCE_CACHED_SPLIT_GROUP_INPUT_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED GUARD FRAMES VERIFIED] %s\n%!" name)source_cached_guard_frames_theorems;;
