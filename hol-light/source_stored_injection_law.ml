(* Persistent representation fact for the actual stored datum. This keeps
   source Prop erasure and arbitrary index packing exactly as constructed. *)
open Con_leche;;
open Source_recorded_lfp_data;;
let SOURCE_LFP_INJECTION_LAW = new_definition
 `source_lfpInjectionLaw S D <=> !phi m j xs.
   source_lfpInjection D phi m j xs=source_injection S(source_lfpLevel D phi)j xs`;;
let SOURCE_LFP_INJECTION_COVERAGE = new_definition
 `source_lfpInjectionCoverage S blocks <=> !D. MEM D blocks ==> source_lfpInjectionLaw S D`;;
let SOURCE_RECORDED_INJECTION_LAW = prove
 (`!S cval env ctx iws p outs.
   source_lfpInjectionLaw S(source_recordedLfpData S cval env ctx iws p outs)`,
  REWRITE_TAC[SOURCE_LFP_INJECTION_LAW;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_INJECTION;
    SOURCE_LFP_LEVEL;SOURCE_LFP_SORT]);;
let SOURCE_INJECTION_COVERAGE_EMPTY = prove
 (`!S. source_lfpInjectionCoverage S []`,
  REWRITE_TAC[SOURCE_LFP_INJECTION_COVERAGE;MEM]);;
let SOURCE_INJECTION_COVERAGE_APPEND = prove
 (`!S blocks cval env ctx iws p outs. source_lfpInjectionCoverage S blocks ==>
   source_lfpInjectionCoverage S(APPEND blocks[source_recordedLfpData S cval env ctx iws p outs])`,
  REWRITE_TAC[SOURCE_LFP_INJECTION_COVERAGE;MEM_APPEND;MEM] THEN
  MESON_TAC[SOURCE_RECORDED_INJECTION_LAW]);;
let SOURCE_STORED_INJECTION_INJECTIVE = prove
 (`!S D phi m j xs j' ys.
   SetTheory S /\ source_lfpInjectionLaw S D /\ ~(source_lfpLevel D phi=0) /\
   source_lfpInjection D phi m j xs=source_lfpInjection D phi m j' ys ==>
   j=j' /\ xs=ys`,
  REWRITE_TAC[SOURCE_LFP_INJECTION_LAW] THEN
  MESON_TAC[SOURCE_INJECTION_INJECTIVE]);;
let source_stored_injection_law_theorems=[
 "SOURCE_RECORDED_INJECTION_LAW",SOURCE_RECORDED_INJECTION_LAW;
 "SOURCE_INJECTION_COVERAGE_EMPTY",SOURCE_INJECTION_COVERAGE_EMPTY;
 "SOURCE_INJECTION_COVERAGE_APPEND",SOURCE_INJECTION_COVERAGE_APPEND;
 "SOURCE_STORED_INJECTION_INJECTIVE",SOURCE_STORED_INJECTION_INJECTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED INJECTION LAW VERIFIED] %s\n%!" name)source_stored_injection_law_theorems;;
