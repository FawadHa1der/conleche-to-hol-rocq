(* Concrete shape readers used by the cached six-slot core. These are
   observational equalities, retaining every branch including negative
   proposition evidence, recursive constructors and erased fields. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_fast_prop;;
open Source_cached_structural_equality;;
open Source_cached_major_rescue;;
open Source_cached_delta_step;;
open Source_cached_iota_fire;;
open Source_cached_native_reduction;;
open Source_cached_projection_reduction;;
open Source_refinement_inference;;
let SOURCE_INDEXED_SIMPLE_READ_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   (!a.source_indexedEtaCtorShape left a=source_indexedEtaCtorShape right a) /\
   (!e.source_indexedIsCtorApp left e=source_indexedIsCtorApp right e) /\
   (!e.source_indexedUnfoldableHead left e=source_indexedUnfoldableHead right e) /\
   (!e.source_indexedHeadHint left e=source_indexedHeadHint right e) /\
   (!cv us.source_indexedIotaNeverProp left cv us=source_indexedIotaNeverProp right cv us) /\
   (!rl cv us.source_indexedIotaCase3 left rl cv us=source_indexedIotaCase3 right rl cv us) /\
   (!c.source_indexedNatOpStored left c=source_indexedNatOpStored right c) /\
   (!c args.source_indexedProjCert left c args=source_indexedProjCert right c args) /\
   (!verified c args.source_indexedProjCertAt left verified c args=source_indexedProjCertAt right verified c args)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_ETA_CTOR_SHAPE;SOURCE_INDEXED_IS_CTOR_APP;
    SOURCE_INDEXED_UNFOLDABLE_HEAD;SOURCE_INDEXED_HEAD_HINT;SOURCE_INDEXED_IOTA_NEVER_PROP;
    SOURCE_INDEXED_IOTA_CASE3;SOURCE_INDEXED_NAT_OP_STORED;SOURCE_INDEXED_PROJ_CERT;
    SOURCE_INDEXED_PROJ_CERT_AT]);;
let SOURCE_INDEXED_PROJECTION_READ_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) /\
   (!n i.source_indexedFindProj left n i=source_indexedFindProj right n i) ==>
   (!tn nf.source_indexedTowerSlots left tn nf=source_indexedTowerSlots right tn nf) /\
   (!ctor np us.source_indexedAndSlots left ctor np us=source_indexedAndSlots right ctor np us) /\
   (!mode sn i c.source_indexedProjectionSelect mode left sn i c=source_indexedProjectionSelect mode right sn i c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_TOWER_SLOTS;SOURCE_INDEXED_AND_SLOTS;
    SOURCE_INDEXED_PROJECTION_SELECT;SOURCE_INDEXED_PROJ_CERT_AT;SOURCE_INDEXED_PROJ_CERT]);;
let SOURCE_INDEXED_UNWRAP_ID_CONGRUENCE = prove
 (`!fuel left right e.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedUnwrapIdDefs left fuel e=source_indexedUnwrapIdDefs right fuel e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_UNWRAP_ID_DEFS] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_INDEXED_PEEL_PIS_CONGRUENCE = prove
 (`!count left right e.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedPeelPisW left count e=source_indexedPeelPisW right count e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a.source_indexedUnwrapIdDefs left 4 a=source_indexedUnwrapIdDefs right 4 a`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_UNWRAP_ID_CONGRUENCE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PEEL_PIS_W] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_INDEXED_HEAD_TYPE_CONGRUENCE = prove
 (`!left right root d e count.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedHeadTypePW left root d e count=source_indexedHeadTypePW right root d e count`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a.source_indexedPeelPisW left count a=source_indexedPeelPisW right count a`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_PEEL_PIS_CONGRUENCE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_HEAD_TYPE_PW]);;
let SOURCE_INDEXED_TYPE_SORT_GO_CONGRUENCE = prove
 (`!e left right root d.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedTypeSortPWGo left root d e=source_indexedTypeSortPWGo right root d e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_TYPE_SORT_PW_GO;SOURCE_INDEXED_HEAD_TYPE_CONGRUENCE]);;
let SOURCE_INDEXED_TYPE_SORT_CONGRUENCE = prove
 (`!left right e.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedTypeSortPW left e=source_indexedTypeSortPW right e`,
  REWRITE_TAC[SOURCE_INDEXED_TYPE_SORT_PW] THEN MESON_TAC[SOURCE_INDEXED_TYPE_SORT_GO_CONGRUENCE]);;
let SOURCE_INDEXED_HEAD_PROOF_CONGRUENCE = prove
 (`!left right e.(!n.source_indexedFind left n=source_indexedFind right n) /\
   (!n.source_indexedFindTable left n=source_indexedFindTable right n) ==>
   source_indexedHeadProofPW left e=source_indexedHeadProofPW right e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a.source_indexedTypeSortPW left a=source_indexedTypeSortPW right a`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_TYPE_SORT_CONGRUENCE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_HEAD_PROOF_PW]);;
let SOURCE_INDEXED_PROOF_PW_CONGRUENCE = prove
 (`!e left right.(!n.source_indexedFind left n=source_indexedFind right n) /\
   (!n.source_indexedFindTable left n=source_indexedFindTable right n) ==>
   source_indexedProofPW left e=source_indexedProofPW right e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_PROOF_PW;SOURCE_INDEXED_HEAD_PROOF_CONGRUENCE]);;
let SOURCE_INDEXED_FAST_PROOF_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) /\
   (!n.source_indexedFindTable left n=source_indexedFindTable right n) ==>
   (!e.source_indexedNotProofFast left e=source_indexedNotProofFast right e) /\
   (!e.source_indexedIsProofFast left e=source_indexedIsProofFast right e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e.source_indexedProofPW left e=source_indexedProofPW right e`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_PROOF_PW_CONGRUENCE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_NOT_PROOF_FAST;SOURCE_INDEXED_IS_PROOF_FAST]);;
let source_cached_shape_congruence_theorems=[
 "SOURCE_INDEXED_SIMPLE_READ_CONGRUENCE",SOURCE_INDEXED_SIMPLE_READ_CONGRUENCE;
 "SOURCE_INDEXED_PROJECTION_READ_CONGRUENCE",SOURCE_INDEXED_PROJECTION_READ_CONGRUENCE;
 "SOURCE_INDEXED_UNWRAP_ID_CONGRUENCE",SOURCE_INDEXED_UNWRAP_ID_CONGRUENCE;
 "SOURCE_INDEXED_PEEL_PIS_CONGRUENCE",SOURCE_INDEXED_PEEL_PIS_CONGRUENCE;
 "SOURCE_INDEXED_HEAD_TYPE_CONGRUENCE",SOURCE_INDEXED_HEAD_TYPE_CONGRUENCE;
 "SOURCE_INDEXED_TYPE_SORT_GO_CONGRUENCE",SOURCE_INDEXED_TYPE_SORT_GO_CONGRUENCE;
 "SOURCE_INDEXED_TYPE_SORT_CONGRUENCE",SOURCE_INDEXED_TYPE_SORT_CONGRUENCE;
 "SOURCE_INDEXED_HEAD_PROOF_CONGRUENCE",SOURCE_INDEXED_HEAD_PROOF_CONGRUENCE;
 "SOURCE_INDEXED_PROOF_PW_CONGRUENCE",SOURCE_INDEXED_PROOF_PW_CONGRUENCE;
 "SOURCE_INDEXED_FAST_PROOF_CONGRUENCE",SOURCE_INDEXED_FAST_PROOF_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED SHAPE CONGRUENCE VERIFIED] %s\n%!" name)source_cached_shape_congruence_theorems;;
