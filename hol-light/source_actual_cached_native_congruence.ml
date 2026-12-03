(* Structural equations, ordered div/mod attempts and reduction pins
   execute identically at equal indexed reads. Failed Boolean attempts
   retain their updated cache; exceptions never skip to a later variant. *)
open Con_leche;;
open Source_actual_cached_knot_congruence;;
open Source_cached_core_congruence;;
open Source_indexed_native_congruence;;
open Source_actual_cached_axiom_twins;;
open Source_actual_cached_nat_equations;;
open Source_actual_cached_wf_types;;
open Source_actual_cached_wf_certificates;;
open Source_actual_cached_wf_variants;;
open Source_actual_cached_reduce_pin;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_env;;
let source_actual_native_read_congruences =
 SUBGOAL_THEN `!n.source_indexedFind left n=source_indexedFind right n`
  ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
 EVERY(List.map source_cached_congr_assume
  [SOURCE_INDEXED_NAT_GUARDS_CONGRUENCE;SOURCE_INDEXED_WF_GUARDS_CONGRUENCE;
   SOURCE_INDEXED_AXIOM_GUARDS_CONGRUENCE]) THEN
 SUBGOAL_THEN `!fuel mode.source_actualCachedKnot fuel mode left=source_actualCachedKnot fuel mode right`
  ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE];ALL_TAC];;
let SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_CONGRUENCE = prove
 (`!eqs fuel mode left right.source_cachedReadEq left right ==>
   source_actualCachedNatEquations eqs fuel mode left=
    source_actualCachedNatEquations eqs fuel mode right`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NAT_EQUATIONS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_CONGRUENCE = prove
 (`!fuel mode left right proposalL proposalR c.
   source_cachedReadEq left right /\
   (!n.source_indexedFind proposalL n=source_indexedFind proposalR n) ==>
   source_actualCachedStructuralNat fuel mode left proposalL c=
    source_actualCachedStructuralNat fuel mode right proposalR c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`proposalL:source_indexed_env`;`proposalR:source_indexed_env`]
    SOURCE_INDEXED_NAT_GUARDS_CONGRUENCE) THEN ASM_REWRITE_TAC[] THEN
  source_cached_congr_keep THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT;SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_TYPE_PINS_CONGRUENCE = prove
 (`!ps fuel mode left right.source_cachedReadEq left right ==>
   source_actualCachedTypePins ps fuel mode left=source_actualCachedTypePins ps fuel mode right`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  source_actual_native_read_congruences THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_TYPE_PINS]);;
let SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_CONGRUENCE = prove
 (`!stmts fuel mode left right c value proofs.source_cachedReadEq left right ==>
   source_actualCachedWfCertificates stmts fuel mode left c value proofs=
    source_actualCachedWfCertificates stmts fuel mode right c value proofs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  source_actual_native_read_congruences THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_WF_CERTIFICATES] THEN
  STRUCT_CASES_TAC(ISPEC `proofs:kexpr list`(cases "list")) THEN ASM_SIMP_TAC[]);;
let SOURCE_ACTUAL_CACHED_WF_PIN_AT_CONGRUENCE = prove
 (`!fuel mode left right c value ps.source_cachedReadEq left right ==>
   source_actualCachedWfPinAt fuel mode left c value ps=source_actualCachedWfPinAt fuel mode right c value ps`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_AT;SOURCE_ACTUAL_CACHED_TYPE_PINS_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_CONGRUENCE = prove
 (`!pins fuel mode left right c value.source_cachedReadEq left right ==>
   source_actualCachedWfPinLoop pins fuel mode left c value=
    source_actualCachedWfPinLoop pins fuel mode right c value`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  source_actual_native_read_congruences THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_LOOP;SOURCE_ACTUAL_CACHED_WF_PIN_AT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_WF_PIN_CONGRUENCE = prove
 (`!fuel mode pins left right proposalL proposalR c.
   source_cachedReadEq left right /\
   (!n.source_indexedFind proposalL n=source_indexedFind proposalR n) ==>
   source_actualCachedWfPin fuel mode pins left proposalL c=
    source_actualCachedWfPin fuel mode pins right proposalR c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`proposalL:source_indexed_env`;`proposalR:source_indexed_env`]
    SOURCE_INDEXED_WF_GUARDS_CONGRUENCE) THEN ASM_REWRITE_TAC[] THEN
  source_cached_congr_keep THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_WF_PIN;SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_REDUCE_PIN_CONGRUENCE = prove
 (`!fuel mode left right proposalL proposalR c value.
   source_cachedReadEq left right /\
   (!n.source_indexedFind proposalL n=source_indexedFind proposalR n) ==>
   source_actualCachedReducePin fuel mode left proposalL c value=
    source_actualCachedReducePin fuel mode right proposalR c value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN source_actual_native_read_congruences THEN
  MP_TAC(ISPECL[`proposalL:source_indexed_env`;`proposalR:source_indexed_env`]
    SOURCE_INDEXED_AXIOM_GUARDS_CONGRUENCE) THEN ASM_REWRITE_TAC[] THEN
  source_cached_congr_keep THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_REDUCE_PIN;SOURCE_INDEXED_REDUCE_GUARD_CONGRUENCE]);;
let source_actual_cached_native_congruence_theorems=[
 "SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_CONGRUENCE",SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_CONGRUENCE",SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_TYPE_PINS_CONGRUENCE",SOURCE_ACTUAL_CACHED_TYPE_PINS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_CONGRUENCE",SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_WF_PIN_AT_CONGRUENCE",SOURCE_ACTUAL_CACHED_WF_PIN_AT_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_CONGRUENCE",SOURCE_ACTUAL_CACHED_WF_PIN_LOOP_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_WF_PIN_CONGRUENCE",SOURCE_ACTUAL_CACHED_WF_PIN_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_REDUCE_PIN_CONGRUENCE",SOURCE_ACTUAL_CACHED_REDUCE_PIN_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NATIVE CONGRUENCE VERIFIED] %s\n%!" name)source_actual_cached_native_congruence_theorems;;
