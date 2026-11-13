(** Exact certified result indices complete the stored constructor fit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono
  StoredLfpDatum StoredIndexProjection TupleTower IndexedCtor IndexProjectionGuard.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexVectorFit.
Section Projection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Theorem checked:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall c j fs is,
  c<StoredLfpDatum.width datum->j<StoredLfpDatum.constructorCount datum c->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho))
    (StoredLfpDatum.fields datum psi c j)fs->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum c psi)is->
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho))))
    (StoredLfpDatum.resultIndices datum psi c j)=is->
  StoredLfpDatum.Fits C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)
    (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum c psi)is)c j fs.
Proof.
  intros psi rho parameters c j fs is bounded selected fields indices equal.
  assert(member:P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum c psi)is)
    (StoredLfpDatum.indices C M H datum psi rho c)).
  { apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact indices. }
  pose proof(StoredLfpDatum.result_indices_fit C M H datum cval clause psi rho parameters c bounded j selected fs fields)as resultFit.
  split;[exact selected|split;[exact fields|]].
  apply(proj1(IndexProjectionGuard.equation C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.indexLevel datum c psi)rho(StoredLfpDatum.indexFields datum c psi)
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)))
    (StoredLfpDatum.resultIndices datum psi c j)_
    (proj2(StoredLfpDatum.indices_graded C M H datum cval clause psi rho parameters c bounded))resultFit member)).
  exact(f_equal(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum c psi))equal).
Qed.
End Projection.
End StoredIndexVectorFit.
Print Assumptions StoredIndexVectorFit.checked.
