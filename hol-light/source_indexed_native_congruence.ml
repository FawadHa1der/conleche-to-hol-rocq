(* Operational native guards and temporary overlays. IdxBelow is used
   where raising the visible bound could otherwise expose hidden local
   entries; no environment validity or native equation is assumed. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_cached_core_congruence;;
open Source_cached_index_congruence;;
open Source_actual_cached_nat_equations;;
open Source_actual_cached_wf_types;;
open Source_actual_cached_reduce_pin;;
open Source_actual_cached_rule_overlay;;
open Source_cached_resolution_walk;;
let SOURCE_INDEXED_BELOW_OVERLAY_FIND = prove
 (`!fe added name.source_indexedBelow fe ==>
   source_indexedFind(source_indexedOverlayWith fe added)name=
    match find_const added name with SOME ci -> SOME ci | NONE -> source_indexedFind fe name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_BELOW] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_FIND;SOURCE_INDEXED_OVERLAY_WITH;SOURCE_INDEXED_OVERLAY;
    SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;APPEND_NIL;
    find_const;LENGTH;ADD_CLAUSES] THEN
  STRUCT_CASES_TAC(ISPEC `find_const(added:constant_info list)name`(cases "option")) THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedMap fe name`(cases "option")) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `a:num#constant_info`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `counter:num`(X_CHOOSE_THEN `ci:constant_info` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `counter<source_indexedVisible fe` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ASM_SIMP_TAC[ARITH_RULE `c<v ==> c<v+k`]]);;
let SOURCE_INDEXED_OVERLAY_RAW_TABLE = prove
 (`!fe added n.source_indexedRawTable(source_indexedOverlayWith fe added)n=
   source_indexedRawTable fe n`,
  REWRITE_TAC[SOURCE_INDEXED_RAW_TABLE;SOURCE_INDEXED_OVERLAY_WITH;
    SOURCE_INDEXED_TABLES;SOURCE_INDEXED_BASE]);;
let SOURCE_INDEXED_TWIN_OVERLAY_READ_EQ = prove
 (`!left right added.source_indexedTwin left right ==>
   source_cachedReadEq(source_indexedOverlayWith left added)(source_indexedOverlayWith right added)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_TWIN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_CACHED_READ_EQ;SOURCE_INDEXED_BELOW_OVERLAY_FIND;
    SOURCE_INDEXED_FIND_TABLE;SOURCE_INDEXED_OVERLAY_RAW_TABLE]);;
let SOURCE_INDEXED_NAT_GUARDS_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   (!n.source_indexedNatMonoDef left n=source_indexedNatMonoDef right n) /\
   (!n ty.source_indexedNatGroundPin left n ty=source_indexedNatGroundPin right n ty) /\
   (!c.source_indexedNatOpGuard left c=source_indexedNatOpGuard right c) /\
   (!c e.source_indexedNatOpCod left c e=source_indexedNatOpCod right c e) /\
   (!c ty.source_indexedNatOpTyPinned left c ty=source_indexedNatOpTyPinned right c ty) /\
   (!c.source_indexedNatOpStoredOk left c=source_indexedNatOpStoredOk right c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`left:source_indexed_env`;`right:source_indexed_env`]
    SOURCE_INDEXED_LITERAL_CONGRUENCE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_NAT_MONO_DEF;SOURCE_INDEXED_NAT_GROUND_PIN;
    SOURCE_INDEXED_NAT_OP_GUARD;SOURCE_INDEXED_NAT_OP_COD;SOURCE_INDEXED_NAT_OP_TYPE_PIN;
    SOURCE_INDEXED_NAT_OP_STORED_OK;GSYM ALL_MEM]);;
let SOURCE_INDEXED_WF_GUARDS_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   (!n.source_indexedTypePinStored left n=source_indexedTypePinStored right n) /\
   (!c.source_indexedDivModEnvGuard left c=source_indexedDivModEnvGuard right c) /\
   (!c value hyps eqE proof.source_indexedDivModCertGuard left c value hyps eqE proof=
     source_indexedDivModCertGuard right c value hyps eqE proof) /\
   (!ps c.source_indexedDivModPinGuard ps left c=source_indexedDivModPinGuard ps right c) /\
   (!ps c value.source_indexedDivModCertsGuard ps left c value=
     source_indexedDivModCertsGuard ps right c value)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`left:source_indexed_env`;`right:source_indexed_env`]
    SOURCE_INDEXED_NAT_GUARDS_CONGRUENCE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e.source_indexedConstsResolve left e=source_indexedConstsResolve right e`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_RESOLUTION_CONGRUENCE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_TYPE_PIN_STORED;SOURCE_INDEXED_WF_ENV_GUARD;
    SOURCE_INDEXED_WF_CERT_GUARD;SOURCE_INDEXED_WF_PIN_GUARD;SOURCE_INDEXED_WF_CERTS_GUARD;
    LET_DEF;LET_END_DEF;GSYM ALL_MEM]);;
let SOURCE_INDEXED_REDUCE_GUARD_CONGRUENCE = prove
 (`!left right c.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedReducePinGuard left c=source_indexedReducePinGuard right c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_REDUCE_PIN_GUARD;SOURCE_INDEXED_RESOLUTION_CONGRUENCE]);;
let source_indexed_native_congruence_theorems=[
 "SOURCE_INDEXED_BELOW_OVERLAY_FIND",SOURCE_INDEXED_BELOW_OVERLAY_FIND;
 "SOURCE_INDEXED_OVERLAY_RAW_TABLE",SOURCE_INDEXED_OVERLAY_RAW_TABLE;
 "SOURCE_INDEXED_TWIN_OVERLAY_READ_EQ",SOURCE_INDEXED_TWIN_OVERLAY_READ_EQ;
 "SOURCE_INDEXED_NAT_GUARDS_CONGRUENCE",SOURCE_INDEXED_NAT_GUARDS_CONGRUENCE;
 "SOURCE_INDEXED_WF_GUARDS_CONGRUENCE",SOURCE_INDEXED_WF_GUARDS_CONGRUENCE;
 "SOURCE_INDEXED_REDUCE_GUARD_CONGRUENCE",SOURCE_INDEXED_REDUCE_GUARD_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED NATIVE CONGRUENCE VERIFIED] %s\n%!" name)source_indexed_native_congruence_theorems;;
