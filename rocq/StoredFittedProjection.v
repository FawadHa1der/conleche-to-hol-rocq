(** A fitted stored constructor's raw result vector is exactly the
    projection of its index tuple, including proof-valued index universes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono
  StoredLfpDatum StoredIndexProjection TupleTower IndexedCtor IndexProjectionGuard.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFittedProjection.
Section Projection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Theorem checked:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall c t j fs,
  c<StoredLfpDatum.width datum->P.mem C t(StoredLfpDatum.indices C M H datum psi rho c)->
  StoredLfpDatum.Fits C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)t c j fs->
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho))))
    (StoredLfpDatum.resultIndices datum psi c j)=
  TupleTowers.projList C M(length(StoredLfpDatum.indexFields datum c psi))t.
Proof.
  intros psi rho parameters c t j fs bounded index payload.
  destruct payload as[selected[fields result]].
  pose proof(StoredLfpDatum.result_indices_fit C M H datum cval clause psi rho parameters c bounded j selected fs fields)as rawFit.
  pose proof(proj2(IndexProjectionGuard.equation C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.indexLevel datum c psi)rho(StoredLfpDatum.indexFields datum c psi)
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)))
    (StoredLfpDatum.resultIndices datum psi c j)t
    (proj2(StoredLfpDatum.indices_graded C M H datum cval clause psi rho parameters c bounded))rawFit index)result)as same.
  unfold IndexedConstructors.indexValue in same;rewrite <-same.
  symmetry;exact(StoredIndexProjection.fitted C M H datum cval clause psi rho c _ parameters bounded rawFit).
Qed.
End Projection.
End StoredFittedProjection.
Print Assumptions StoredFittedProjection.checked.
