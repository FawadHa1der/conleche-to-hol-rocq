(** Guarded stored class carriers expose an actual fitted constructor.
    At positive payload levels, an injection at a known source position
    uniquely determines that payload, even for a previously stored class. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Access HoleMono CtorReturn
  StoredLfpDatum StoredClassFamily StoredCarrierPresentation.
Unset Implicit Arguments.
Module StoredClassPresentation.
Section Classes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:nat->StoredLfpDatum.Data V)(psi:nat->Name->nat)
  (frame:nat->nat->V)(member:nat->nat)(guard:nat->Prop)
  (cval:Name->(Name->nat)->V)(count:nat).
Hypothesis stored:forall c,c<count->StoredLfpDatum.Clause C M H(datum c)cval.
Hypothesis bounded:forall c,c<count->member c<StoredLfpDatum.width(datum c).
Hypothesis parameters:forall c,c<count->guard c->StoredLfpDatum.ParameterSat C M H(datum c)(psi c)(frame c).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Abbreviation indices:=(StoredClassFamily.indices C M H datum psi frame member guard).
Local Abbreviation carrier:=(StoredClassFamily.carrier C M H datum psi frame member).
Local Abbreviation injection:=(StoredClassFamily.injection datum psi member).
Local Abbreviation fitted:=(StoredClassFamily.fitted C M H datum psi frame member).
Theorem presentation:forall c t x,c<count->P.mem C t(indices c)->P.mem C x(P.app C M(carrier c)t)->
  exists j fs,fitted c t j fs /\x=injection c j fs.
Proof.
  intros c t x cb index value.
  destruct(StoredClassFamily.index_member C M H datum psi frame member guard c t index)as[valid rawIndex].
  exact(StoredCarrierPresentation.presentation C M H(datum c)cval(stored c cb)TupleExt TreeMeta
    (psi c)(frame c)(parameters c cb valid)(member c)t x(bounded c cb)rawIndex value).
Qed.
Theorem nonpoint:forall c t x,c<count->P.mem C t(indices c)->
  StoredLfpDatum.level(datum c)(psi c)<>0->P.mem C x(P.app C M(carrier c)t)->x<>P.pt C M.
Proof.
  intros c t x cb index positive value.
  destruct(presentation c t x cb index value)as[j[fs[fit equal]]];rewrite equal.
  exact(StoredLfpDatum.injection_nonpoint C M H(datum c)cval(stored c cb)(psi c)positive(member c)j fs).
Qed.
Theorem decode_positive:forall c t j fs,c<count->P.mem C t(indices c)->
  StoredLfpDatum.level(datum c)(psi c)<>0->j<StoredLfpDatum.constructorCount(datum c)(member c)->
  length fs=length(StoredLfpDatum.fields(datum c)(psi c)(member c)j)->
  P.mem C(injection c j fs)(P.app C M(carrier c)t)->fitted c t j fs.
Proof.
  intros c t j fs cb index positive selected countFields value.
  destruct(presentation c t(injection c j fs)cb index value)as[j'[fs'[fit equal]]].
  destruct(StoredLfpDatum.injection_injective C M H(datum c)cval(stored c cb)(psi c)positive
    (member c)(bounded c cb)j fs j' fs' selected(proj1 fit)countFields
    (ConstructorReturnReading.spineFit_length _ _ _ _ _ _ _ _(proj1(proj2 fit)))equal)as[sameJ sameFields].
  subst j' fs';exact fit.
Qed.
End Classes.
End StoredClassPresentation.
Print Assumptions StoredClassPresentation.decode_positive.
