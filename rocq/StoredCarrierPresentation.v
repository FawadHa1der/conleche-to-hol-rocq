(** Every element of a stored least fixed point has an actual fitted
    constructor payload. This follows from its constructed accessibility
    and fibre laws, including proposition-valued families. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Tuple Syntax
  StoredLfpDatum StoredLfpAccess.
Unset Implicit Arguments.
Module StoredCarrierPresentation.
Section Presentation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable datum:StoredLfpDatum.Data V.
Variable cval:Name->(Name->nat)->V.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem presentation:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->
  forall m idx x,m<StoredLfpDatum.width datum->P.mem C idx(StoredLfpDatum.indices C M H datum psi rho m)->
  P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi rho m)idx)->
  exists j xs,StoredLfpDatum.Fits C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)idx m j xs /\
    x=StoredLfpDatum.injection datum psi m j xs.
Proof.
  intros psi rho sat m idx x member index value.
  apply(proj1(StoredLfpDatum.fibre C M H datum cval clause psi rho sat
    (StoredLfpDatum.carrier C M H datum psi rho)(Tuples.lfpTuple_mem C M H _ _ _ _)m member idx index x)).
  exact(Tuples.lfpTuple_fixed C M H _ _ _ _
    (StoredLfpAccess.closed C M H datum cval clause TupleExt TreeMeta psi rho sat)
    (StoredLfpAccess.monotone C M H datum cval clause psi rho sat)
    (StoredLfpDatum.maps C M H datum cval clause psi rho sat)m member idx index x value).
Qed.
End Presentation.
End StoredCarrierPresentation.
Print Assumptions StoredCarrierPresentation.presentation.
