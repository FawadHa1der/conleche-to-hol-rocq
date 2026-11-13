(* Close support preservation for the actual four term-producing slots of
   the source fuel knot, with stored syntax obligations kept explicit. *)
open Con_leche;;
open Source_resolution_normal;;
let SOURCE_RESOLUTION_STORED = new_definition
 `source_resolutionStored support env <=> source_resolutionTypes support env /\ source_resolutionProjections support env /\
   source_resolutionValues support env /\ source_resolutionRules support env /\ source_resolutionInstalledHeads support env /\
   source_resolutionNative support env`;;
let SOURCE_RESOLUTION_KNOT_ZERO = prove
 (`!support env mode. source_resolutionCalls support env(source_pureKnot mode 0)`,
  REWRITE_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_PURE_KNOT;SOURCE_CORE_KNOT;
   SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;SOURCE_CALL_INFER;SOURCE_CALL_INFERIO;SOURCE_FAIL;distinctness "sum"]);;
let SOURCE_RESOLUTION_KNOT = prove
 (`!fuel support env mode. source_resolutionStored support env ==>
   source_resolutionCalls support env(source_pureKnot mode fuel)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL [MESON_TAC[SOURCE_RESOLUTION_KNOT_ZERO];ALL_TAC] THEN
  DISCH_TAC THEN SUBGOAL_THEN `source_resolutionCalls support env(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_KNOT_CORE_SLOT;SOURCE_KNOT_WHNF_SLOT;SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_IO_SLOT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLUTION_STORED;SOURCE_CORE_BODY_RESOLVES];
    ASM_MESON_TAC[SOURCE_RESOLUTION_STORED;SOURCE_WHNF_BODY_RESOLVES];
    ASM_MESON_TAC[SOURCE_RESOLUTION_STORED;SOURCE_INFER_BOTH_RESOLVE];
    ASM_MESON_TAC[SOURCE_RESOLUTION_STORED;SOURCE_INFER_BOTH_RESOLVE]]);;
let SOURCE_RESOLUTION_CORE = prove
 (`!support env mode. source_resolutionStored support env ==> source_resolutionCalls support env(source_core mode)`,
  REWRITE_TAC[SOURCE_CORE] THEN MESON_TAC[SOURCE_RESOLUTION_KNOT]);;
let source_resolution_knot_theorems=[
 "SOURCE_RESOLUTION_KNOT_ZERO",SOURCE_RESOLUTION_KNOT_ZERO;
 "SOURCE_RESOLUTION_KNOT",SOURCE_RESOLUTION_KNOT;
 "SOURCE_RESOLUTION_CORE",SOURCE_RESOLUTION_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION KNOT VERIFIED] %s\n%!" name)source_resolution_knot_theorems;;
