(* Frozen/current raw-reading agreement is retained separately from typed
   GradedTransfer. It covers exactly resolved names and is constructed by
   the actual value installers, including every projection/literal dependency. *)
open Con_leche;;
open Source_stored_lfp_domain_state;;
open Source_ctor_retained_names;;
let SOURCE_LFP_NAME_COVERAGE = new_definition
 `source_lfpNameCoverage env cval blocks <=> !D. MEM D blocks ==>
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`;;
let SOURCE_LFP_NAME_COVERAGE_EMPTY = prove
 (`!env cval. source_lfpNameCoverage env cval []`,
  REWRITE_TAC[SOURCE_LFP_NAME_COVERAGE;MEM]);;
let SOURCE_LFP_NAME_COVERAGE_EXTEND = prove
 (`!env cval out next blocks. source_lfpNameCoverage env cval blocks /\
   source_retainedNames cval env next out ==> source_lfpNameCoverage out next blocks`,
  REWRITE_TAC[SOURCE_LFP_NAME_COVERAGE] THEN MESON_TAC[SOURCE_RETAINED_NAMES_TRANS]);;
let SOURCE_LFP_NAME_COVERAGE_APPEND = prove
 (`!env cval blocks D. source_lfpNameCoverage env cval blocks /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env ==>
   source_lfpNameCoverage env cval(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_NAME_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let SOURCE_LFP_SUPPORTED_STATE = new_definition
 `source_lfpSupportedState S env cval blocks <=>
   source_lfpReadingState S env cval blocks /\ source_lfpNameCoverage env cval blocks`;;
let SOURCE_LFP_SUPPORTED_STATE_EMPTY = prove
 (`!S cval. source_lfpSupportedState S Env_empty cval []`,
  REWRITE_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE_EMPTY;SOURCE_LFP_NAME_COVERAGE_EMPTY]);;
let source_stored_lfp_names_theorems=[
 "SOURCE_LFP_NAME_COVERAGE_EMPTY",SOURCE_LFP_NAME_COVERAGE_EMPTY;
 "SOURCE_LFP_NAME_COVERAGE_EXTEND",SOURCE_LFP_NAME_COVERAGE_EXTEND;
 "SOURCE_LFP_NAME_COVERAGE_APPEND",SOURCE_LFP_NAME_COVERAGE_APPEND;
 "SOURCE_LFP_SUPPORTED_STATE_EMPTY",SOURCE_LFP_SUPPORTED_STATE_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP NAMES VERIFIED] %s\n%!" name)source_stored_lfp_names_theorems;;
