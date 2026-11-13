(** Positive stored indexed carriers exclude both off-domain constructor
    values. Consequently an actual curried constructor exposes its source
    constructor position and payload at every positive target instance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Access
  BlockPositivity SpineModel FlatBlockAccess CurriedConstructorInstall ConstructorInstanceShape
  IndexedCtor StoredLfpDatum StoredCarrierPresentation SourceProjectionTypes StoredConstructorRuntime.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexedRuntime.
Section Runtime.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis indexed:forall psi c j fs,StoredLfpDatum.injection datum psi c j fs=
  IndexedConstructors.injection C M(StoredLfpDatum.level datum psi)j fs.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem proper:forall psi rho c index value,
  StoredLfpDatum.ParameterSat C M H datum psi rho->c<StoredLfpDatum.width datum->
  StoredLfpDatum.level datum psi<>0->P.mem C index(StoredLfpDatum.indices C M H datum psi rho c)->
  P.mem C value(P.app C M(StoredLfpDatum.carrier C M H datum psi rho c)index)->
  value<>P.empty C M /\value<>P.pt C M.
Proof.
  intros psi rho c index value sat member positive indexMember valueMember.
  destruct(StoredCarrierPresentation.presentation C M H datum cval clause TupleExt TreeMeta
    psi rho sat c index value member indexMember valueMember)as[j[fs[fit equal]]].
  rewrite equal,indexed;destruct(StoredLfpDatum.level datum psi);[contradiction|split].
  - apply(P.kpair_ne_empty M H).
  - intro impossible;exact(P.pt_ne_kpair M H _ _(eq_sym impossible)).
Qed.
Theorem application:forall env c j np nf,
  c<StoredLfpDatum.width datum->forall theta us ps fs psi rho index,
  length ps=np->length fs=nf->StoredLfpDatum.level datum psi<>0->
  StoredLfpDatum.ParameterSat C M H datum psi rho->
  P.mem C index(StoredLfpDatum.indices C M H datum psi rho c)->
  P.mem C(SpineModel.apps(SourceProjectionTypes.head cval env theta(StoredLfpDatum.constructorName datum c j)us)(ps++fs))
    (P.app C M(StoredLfpDatum.carrier C M H datum psi rho c)index)->
  forall frozen frozenValues actual ctx w u ids data base pds,
  length pds=np->length(nth j(FlatBlockAccessibility.fields ctx data c)[])=nf->
  SourceProjectionTypes.head cval env theta(StoredLfpDatum.constructorName datum c j)us=
    CurriedConstructorInstallation.curried C M H frozenValues frozen actual ctx w u ids data base pds c j->
  SpineModel.apps(SourceProjectionTypes.head cval env theta(StoredLfpDatum.constructorName datum c j)us)(ps++fs)=
    StoredLfpDatum.injection datum psi c j fs.
Proof.
  intros env c j np nf member theta us ps fs psi rho index params fields positive sat indexMember valueMember
    frozen frozenValues actual ctx w u ids data base pds paramCount fieldCount head.
  destruct(proper psi rho c index _ sat member positive indexMember valueMember)as[nonempty nonpoint].
  rewrite head in nonempty,nonpoint|-*;rewrite indexed.
  eapply(ConstructorInstanceShape.positive_result C M H frozenValues frozen actual ctx w u ids data base pds).
  - exact positive.
  - rewrite paramCount;exact params.
  - rewrite fieldCount;exact fields.
  - exact nonempty.
  - exact nonpoint.
Qed.
End Runtime.
End StoredIndexedRuntime.
Print Assumptions StoredIndexedRuntime.application.
