(** Progressive index-domain agreement survives replacing the valuation
    below the actual parameter prefix. Raw former closure supplies the
    bound; no whole-valuation equality is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono CtorReturn StoredLfpDatum StoredFormerSyntax StoredIndexBase BoundedTelescopeFrames TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexDomainBase.
Section Domains.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma bounded:forall cv env psi fs k,BoundedTelescopeFrames.Bounded k fs->forall rho rho',
  BoundedTelescopeFrames.Agree k rho rho'->TelescopeAgreement.Equal C M H cv env psi rho rho' fs.
Proof.
  intros cv env psi fs;induction fs;intros k bounds rho rho' agree;[exact I|].
  destruct bounds as[head tail];split.
  - exact(interp_bounded_ext cv env psi a k rho rho' head agree).
  - intro x;apply(IHfs(S k)tail);apply BoundedTelescopeFrames.push_agree;exact agree.
Qed.
Lemma trans:forall cv env psi fs rho mid last,
  TelescopeAgreement.Equal C M H cv env psi rho mid fs->
  TelescopeAgreement.Equal C M H cv env psi mid last fs->
  TelescopeAgreement.Equal C M H cv env psi rho last fs.
Proof.
  intros cv env psi fs;induction fs;intros rho mid last left right;[exact I|].
  destruct left as[head tail];destruct right as[head' tail'];split;[etransitivity;eassumption|].
  intro x;exact(IHfs _ _ _(tail x)(tail' x)).
Qed.
Theorem rebase:forall env cval datum,
  StoredLfpDatum.Clause C M H datum cval->StoredFormerSyntax.Holds env cval datum->
  forall m psi ps rho base,m<StoredLfpDatum.members datum->length ps=length(StoredLfpDatum.params datum psi)->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList ps rho)(HoleMonotonicity.consList ps base)(StoredLfpDatum.indexFields datum m psi).
Proof.
  intros env cval datum clause syntax m psi ps rho base member count.
  apply(bounded _ _ _ _ _(StoredIndexBase.bounded C M H env cval datum clause syntax m member psi)).
  intros i inside;apply ConstructorReturnReading.consList_low;lia.
Qed.
End Domains.
End StoredIndexDomainBase.
Print Assumptions StoredIndexDomainBase.rebase.
