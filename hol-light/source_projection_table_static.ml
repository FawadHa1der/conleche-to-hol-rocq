(* Table insertion preserves the old nonprojection semantic laws.  New
   projection typing and field equations are established separately from
   the executed constructor and table operations. *)
open Con_leche;;
open Source_table_graded_transfer;;
open Source_table_field_laws;;
open Source_unit_types;;
open Source_eta_values;;
open Source_eta_build_family;;
open Source_nat_availability;;
open Source_literals;;
open Source_value_scope;;
open Source_runtime_iota_shape;;
open Source_rule_scope;;
open Source_k_capability_state;;
open Source_sort_capability_state;;
open Source_resolution_eta_guards;;
open Source_nat_growth;;
open Source_native;;
open Source_nat_invariant;;
open Source_nat_wf_invariant;;
open Source_basis_reduce;;
open Source_trust_pins;;
let SOURCE_TABLE_STATIC_VALUES = prove
 (`!S cval env out. env_consts out=env_consts env ==>
   (source_unitTypes S cval out <=> source_unitTypes S cval env) /\
   (source_etaValues S cval out <=> source_etaValues S cval env) /\
   (source_etaBuildValues S cval out <=> source_etaBuildValues S cval env) /\
   (source_natGuarded out <=> source_natGuarded env) /\
   (source_envScoped out <=> source_envScoped env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_UNIT_TYPES;SOURCE_ETA_VALUES;SOURCE_ETA_BUILD_VALUES;SOURCE_ETA_BUILD_FAMILY;
    SOURCE_NAT_GUARDED;SOURCE_NAT_SUPPORTED;SOURCE_ENV_SCOPED] THEN
  ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS;SOURCE_PROJECTION_HEAD_CONSTS]);;
let SOURCE_RUNTIME_IOTA_SAME_CONSTANTS = prove
 (`!env out. env_consts out=env_consts env ==>
   (source_runtimeIotaShape out <=> source_runtimeIotaShape env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find out=Env_find env` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE;SOURCE_RULES_SCOPED;SOURCE_RULE_RHS_SCOPED;
    SOURCE_K_SHAPE_STATE;SOURCE_SORT_GUARD_STATE;SOURCE_STORED_ETA_GUARDS;
    SOURCE_INFO_ETA_GUARD;SOURCE_RULE_ETA_GUARD] THEN ASM_REWRITE_TAC[]);;
let SOURCE_TABLE_CERTIFICATES = prove
 (`!S cval env out.
   SetTheory S /\ GradedEnvModel S env cval /\ env_consts out=env_consts env /\
   (!sn i. (?entry. Env_findProj env sn i=SOME entry) ==>
      ?entry. Env_findProj out sn i=SOME entry) /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_reduceInvariant S cval env ==>
   source_natCertified S cval out /\ source_wfCertified S cval out /\
   source_reduceInvariant S cval out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env cval out /\ source_lookupGrowth env out`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TABLE_GROWTH THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS]];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NAT_CERTIFIED_CONSERVATIVE THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SOURCE_NAT_OP_STORED;SOURCE_TABLE_FIND_SAME_CONSTANTS];
    MATCH_MP_TAC SOURCE_WF_CERTIFIED_CONSERVATIVE THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SOURCE_NAT_OP_STORED;SOURCE_TABLE_FIND_SAME_CONSTANTS];
    MATCH_MP_TAC SOURCE_REDUCE_INVARIANT_TRANSFER THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SOURCE_REDUCE_STORED_EXACT;SOURCE_TABLE_FIND_SAME_CONSTANTS]]);;
let source_projection_table_static_theorems=[
 "SOURCE_TABLE_STATIC_VALUES",SOURCE_TABLE_STATIC_VALUES;
 "SOURCE_RUNTIME_IOTA_SAME_CONSTANTS",SOURCE_RUNTIME_IOTA_SAME_CONSTANTS;
 "SOURCE_TABLE_CERTIFICATES",SOURCE_TABLE_CERTIFICATES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE STATIC VERIFIED] %s\n%!" name)source_projection_table_static_theorems;;
