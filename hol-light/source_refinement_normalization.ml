(* Exact weak-head core and outer loop success refinement. The loop's
   source fuel is unchanged; this transports only the recursive call record. *)
open Con_leche;;
open Source_inference;;
open Source_whnf_core;;
open Source_whnf_loop;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_refinement_major;;
let SOURCE_REDUCE_PROJ_CORE_REFINES = prove
 (`!mode env left right d sn i e. source_callsRefines env left right ==>
   source_resultRefines(source_reduceProjCore mode left env d sn i e)(source_reduceProjCore mode right env d sn i e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_REDUCE_PROJ_CORE;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_PROJ_LIT_REFINES]);;
let SOURCE_WHNF_CORE_APP_REFINES = prove
 (`!mode env left right cheap d f a. source_callsRefines env left right ==>
   source_resultRefines(source_whnfCoreApp mode left env cheap d f a)(source_whnfCoreApp mode right env cheap d f a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_WHNF_CORE_APP;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_RUN_IOTA_REFINES]);;
let SOURCE_WHNF_CORE_BODY_REFINES = prove
 (`!mode env left right cheap d e. source_callsRefines env left right ==>
   source_resultRefines(source_whnfCoreBody mode left env cheap d e)
    (source_whnfCoreBody mode right env cheap d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_WHNF_CORE_BODY] THEN
  source_refinement_tac[SOURCE_WHNF_CORE_APP_REFINES;SOURCE_REDUCE_PROJ_CORE_REFINES]);;
let SOURCE_WHNF_LOOP_REFINES = prove
 (`!fuel env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_whnfLoop left env d fuel e)(source_whnfLoop right env d fuel e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_WHNF_LOOP;SOURCE_WHNF_STEP] THEN
  source_refinement_tac[SOURCE_REDUCE_NAT_REFINES]);;
let SOURCE_WHNF_BODY_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_whnfBody left env d e)(source_whnfBody right env d e)`,
  SIMP_TAC[SOURCE_WHNF_BODY;SOURCE_WHNF_LOOP_REFINES]);;
let source_refinement_normalization_theorems=[
 "SOURCE_REDUCE_PROJ_CORE_REFINES",SOURCE_REDUCE_PROJ_CORE_REFINES;
 "SOURCE_WHNF_CORE_APP_REFINES",SOURCE_WHNF_CORE_APP_REFINES;
 "SOURCE_WHNF_CORE_BODY_REFINES",SOURCE_WHNF_CORE_BODY_REFINES;
 "SOURCE_WHNF_LOOP_REFINES",SOURCE_WHNF_LOOP_REFINES;
 "SOURCE_WHNF_BODY_REFINES",SOURCE_WHNF_BODY_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REFINEMENT NORMALIZATION VERIFIED] %s\n%!" name)source_refinement_normalization_theorems;;

