(* Monotonicity of the intermediate pure mirrors, from their literal
   recursion and the separately derived concrete knot monotonicity. *)
open Con_leche;;
open Source_cached_bulk_mirrors;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_knot_fuel_monotone;;
open Source_fuel_run_composition;;
let SOURCE_BULK_LAMS_LEAF_REFINES = prove
 (`!env left right d t k fvs stack. source_callsRefines env left right ==>
   source_resultRefines(source_bulkLamsLeaf left env d t k fvs stack)
    (source_bulkLamsLeaf right env d t k fvs stack)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BULK_LAMS_LEAF] THEN source_refinement_tac[]);;
let SOURCE_BULK_PIS_LEAF_REFINES = prove
 (`!env left right d t k fvs stack. source_callsRefines env left right ==>
   source_resultRefines(source_bulkPisLeaf left env d t k fvs stack)
    (source_bulkPisLeaf right env d t k fvs stack)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BULK_PIS_LEAF] THEN source_refinement_tac[]);;
let SOURCE_BULK_LAMS_LOOP_REFINES = prove
 (`!peel env left right d t k fvs stack. source_callsRefines env left right ==>
   source_resultRefines(source_bulkLamsLoop peel left env d t k fvs stack)
    (source_bulkLamsLoop peel right env d t k fvs stack)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_BULK_LAMS_LOOP;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_BULK_LAMS_LEAF_REFINES]);;
let SOURCE_BULK_PIS_LOOP_REFINES = prove
 (`!peel env left right d t k fvs stack. source_callsRefines env left right ==>
   source_resultRefines(source_bulkPisLoop peel left env d t k fvs stack)
    (source_bulkPisLoop peel right env d t k fvs stack)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_BULK_PIS_LOOP;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_BULK_PIS_LEAF_REFINES]);;
let SOURCE_BULK_SPINE_REFINES = prove
 (`!args full env left right d ty accumulated. source_callsRefines env left right ==>
   source_resultRefines(source_bulkSpine full args left env d ty accumulated)
    (source_bulkSpine full args right env d ty accumulated)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_BULK_SPINE] THEN source_refinement_tac[SOURCE_DEFEQ_ARG_REFINES]);;
let SOURCE_BULK_LAMS_FUEL_MONOTONE = prove
 (`!mode env peel d t k fvs stack.
   source_fuelMonotone(\fuel.source_bulkLamsLoop peel(source_pureKnot mode fuel)env d t k fvs stack)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_BULK_LAMS_LOOP_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_BULK_PIS_FUEL_MONOTONE = prove
 (`!mode env peel d t k fvs stack.
   source_fuelMonotone(\fuel.source_bulkPisLoop peel(source_pureKnot mode fuel)env d t k fvs stack)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_BULK_PIS_LOOP_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_BULK_SPINE_FUEL_MONOTONE = prove
 (`!mode env full args d ty accumulated.
   source_fuelMonotone(\fuel.source_bulkSpine full args(source_pureKnot mode fuel)env d ty accumulated)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_BULK_SPINE_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let source_cached_bulk_mirror_fuel_theorems=[
 "SOURCE_BULK_LAMS_LEAF_REFINES",SOURCE_BULK_LAMS_LEAF_REFINES;
 "SOURCE_BULK_PIS_LEAF_REFINES",SOURCE_BULK_PIS_LEAF_REFINES;
 "SOURCE_BULK_LAMS_LOOP_REFINES",SOURCE_BULK_LAMS_LOOP_REFINES;
 "SOURCE_BULK_PIS_LOOP_REFINES",SOURCE_BULK_PIS_LOOP_REFINES;
 "SOURCE_BULK_SPINE_REFINES",SOURCE_BULK_SPINE_REFINES;
 "SOURCE_BULK_LAMS_FUEL_MONOTONE",SOURCE_BULK_LAMS_FUEL_MONOTONE;
 "SOURCE_BULK_PIS_FUEL_MONOTONE",SOURCE_BULK_PIS_FUEL_MONOTONE;
 "SOURCE_BULK_SPINE_FUEL_MONOTONE",SOURCE_BULK_SPINE_FUEL_MONOTONE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BULK MIRROR FUEL VERIFIED] %s\n%!" name)source_cached_bulk_mirror_fuel_theorems;;
