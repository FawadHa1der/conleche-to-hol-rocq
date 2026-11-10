(** Basis recursor runtime evidence survives arbitrary later declarations and
    projection tables. Only the packages already loaded with this particular
    recursor are needed; no basis-only restriction is imposed on future entries. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BasisSyntax
  BlockInstall CoreReduction CoreKnot MajorPreparation IotaRunFacts SourceClaims SourceKnot
  SourceBasisEnvironment SourceBasisStage SourceBasisFacts SourceOrdinaryShape SourceNatKnotReduction
  SourceQuotDispatch SourceEqReduction SourceEmptyIota SourceModelExtension SourceRecursorEvidence.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisRecursorEvidence.
Import BlockInstallation CoreReduction CoreKnot.
Module B:=BasisSyntax.
Module BE:=SourceBasisEnvironment.
Section Iota.
Context {V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V).
Hypothesis whole:SourceBasisFacts.Whole env.
Hypothesis quot_eq:SourceBasisFacts.Loaded env BasisQuot ->SourceBasisFacts.Loaded env BasisEq.
Hypothesis agreement:forall c ci,Env_find env c=Some ci ->Env_find BE.env c=Some ci ->forall phi,
  cval c phi=em_cval(@BE.model V C M H)c phi.
Lemma value:forall next(model:EnvModel next),SourceModelExtension.Holds env cval next(em_cval model)->
  forall c ci,Env_find env c=Some ci->Env_find BE.env c=Some ci->forall phi,
  em_cval model c phi=em_cval(@BE.model V C M H)c phi.
Proof.
  intros next model extension c ci hf hb phi.
  rewrite(SourceModelExtension.leaf env cval next(em_cval model)extension c ci hf phi).
  exact(agreement c ci hf hb phi).
Qed.
Theorem entry:forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->
  Env_find BE.env c=Some(CIRec cv mi rp rules)->SourceRecursorEvidence.At env cval c cv mi rp rules.
Proof.
  intros c cv mi rp rules hfind hb next model extension hn phi fuel mode hv lower d e us reduct hh hr.
  pose proof(SourceModelExtension.lookup env cval next(em_cval model)extension)as keep.
  destruct(BE.recursors c cv mi rp rules hb)as[hc|[hc|[hc|[hc|[hc|hc]]]]];subst c.
  - assert(loaded:SourceBasisFacts.Loaded env BasisQuot).
    { eapply(SourceBasisFacts.present env whole BasisQuot B.quotIndStored);
        [cbn[SourceBasisStage.declarations B.natBasis];right;right;right;left;reflexivity|eexists;exact hfind]. }
    pose proof(quot_eq loaded)as eqloaded.
    assert(h_quotName:Env_find env quotName=Some B.quotRaw)by(apply(loaded B.quotRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotMkName:Env_find env quotMkName=Some B.quotMkRaw)by(apply(loaded B.quotMkRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotLiftName:Env_find env quotLiftName=Some B.quotLiftStored)by(apply(loaded B.quotLiftStored);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotIndName:Env_find env quotIndName=Some B.quotIndStored)by(apply(loaded B.quotIndStored);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotSoundName:Env_find env quotSoundName=Some B.quotSoundRaw)by(apply(loaded B.quotSoundRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_eqName:Env_find env eqName=Some B.eqRaw)by(apply(eqloaded B.eqRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exact(@SourceQuotDispatch.quotient V C M H next model phi (keep _ _ h_quotName) (keep _ _ h_quotMkName) (keep _ _ h_eqName) (keep _ _ h_quotLiftName) (keep _ _ h_quotIndName) (keep _ _ h_quotSoundName)
      (fun psi=>eq_trans(value next model extension quotMkName B.quotMkRaw h_quotMkName eq_refl psi)(@BE.quot_mk_value V C M H psi))(fun psi=>eq_trans(value next model extension quotLiftName B.quotLiftStored h_quotLiftName eq_refl psi)(@BE.quot_lift_value V C M H psi))(fun psi=>eq_trans(value next model extension quotIndName B.quotIndStored h_quotIndName eq_refl psi)(@BE.quot_ind_value V C M H psi))
      fuel mode hv lower d e reduct quotIndName us hh(or_intror eq_refl)hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisQuot).
    { eapply(SourceBasisFacts.present env whole BasisQuot B.quotLiftStored);
        [cbn[SourceBasisStage.declarations B.natBasis];right;right;left;reflexivity|eexists;exact hfind]. }
    pose proof(quot_eq loaded)as eqloaded.
    assert(h_quotName:Env_find env quotName=Some B.quotRaw)by(apply(loaded B.quotRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotMkName:Env_find env quotMkName=Some B.quotMkRaw)by(apply(loaded B.quotMkRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotLiftName:Env_find env quotLiftName=Some B.quotLiftStored)by(apply(loaded B.quotLiftStored);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotIndName:Env_find env quotIndName=Some B.quotIndStored)by(apply(loaded B.quotIndStored);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_quotSoundName:Env_find env quotSoundName=Some B.quotSoundRaw)by(apply(loaded B.quotSoundRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_eqName:Env_find env eqName=Some B.eqRaw)by(apply(eqloaded B.eqRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exact(@SourceQuotDispatch.quotient V C M H next model phi (keep _ _ h_quotName) (keep _ _ h_quotMkName) (keep _ _ h_eqName) (keep _ _ h_quotLiftName) (keep _ _ h_quotIndName) (keep _ _ h_quotSoundName)
      (fun psi=>eq_trans(value next model extension quotMkName B.quotMkRaw h_quotMkName eq_refl psi)(@BE.quot_mk_value V C M H psi))(fun psi=>eq_trans(value next model extension quotLiftName B.quotLiftStored h_quotLiftName eq_refl psi)(@BE.quot_lift_value V C M H psi))(fun psi=>eq_trans(value next model extension quotIndName B.quotIndStored h_quotIndName eq_refl psi)(@BE.quot_ind_value V C M H psi))
      fuel mode hv lower d e reduct quotLiftName us hh(or_introl eq_refl)hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisNat).
    { eapply(SourceBasisFacts.present env whole BasisNat B.natRecRaw);
        [cbn[SourceBasisStage.declarations B.natBasis];right;right;right;left;reflexivity|eexists;exact hfind]. }
    assert(h_natName:Env_find env natName=Some B.natRaw)by(apply(loaded B.natRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_natZeroName:Env_find env natZeroName=Some B.natZeroRaw)by(apply(loaded B.natZeroRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_natSuccName:Env_find env natSuccName=Some B.natSuccRaw)by(apply(loaded B.natSuccRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_natRecName:Env_find env natRecName=Some B.natRecRaw)by(apply(loaded B.natRecRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exact(@SourceNatKnotReduction.dispatch V C M H next model phi (keep _ _ h_natName) (keep _ _ h_natZeroName) (keep _ _ h_natSuccName) (keep _ _ h_natRecName)
      (fun psi=>eq_trans(value next model extension natName B.natRaw h_natName eq_refl psi)(@BE.nat_value V C M H psi))(fun psi=>eq_trans(value next model extension natZeroName B.natZeroRaw h_natZeroName eq_refl psi)(@BE.zero_value V C M H psi))(fun psi=>eq_trans(value next model extension natSuccName B.natSuccRaw h_natSuccName eq_refl psi)(@BE.succ_value V C M H psi))(fun psi=>eq_trans(value next model extension natRecName B.natRecRaw h_natRecName eq_refl psi)(@BE.nat_rec_value V C M H psi))
      fuel mode hv lower d e reduct us hh hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisEq).
    { eapply(SourceBasisFacts.present env whole BasisEq B.eqRecStored);
        [cbn[SourceBasisStage.declarations B.natBasis];right;right;left;reflexivity|eexists;exact hfind]. }
    assert(h_eqName:Env_find env eqName=Some B.eqRaw)by(apply(loaded B.eqRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_eqReflName:Env_find env eqReflName=Some B.eqReflRaw)by(apply(loaded B.eqReflRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_eqRecName:Env_find env eqRecName=Some B.eqRecStored)by(apply(loaded B.eqRecStored);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exact(@SourceEqReduction.dispatch V C M H next model phi (keep _ _ h_eqName) (keep _ _ h_eqReflName) (keep _ _ h_eqRecName)
      (fun psi=>eq_trans(value next model extension eqName B.eqRaw h_eqName eq_refl psi)(@BE.eq_value V C M H psi))(fun psi=>eq_trans(value next model extension eqReflName B.eqReflRaw h_eqReflName eq_refl psi)(@BE.refl_value V C M H psi))(fun psi=>eq_trans(value next model extension eqRecName B.eqRecStored h_eqRecName eq_refl psi)(@BE.eq_rec_value V C M H psi))
      mode(majorCalls(pureKnot mode fuel))d e reduct us hh hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisEmpty).
    { eapply(SourceBasisFacts.present env whole BasisEmpty B.emptyRecRaw);
        [cbn[SourceBasisStage.declarations B.natBasis];right;left;reflexivity|eexists;exact hfind]. }
    assert(h_emptyRecName:Env_find env emptyRecName=Some B.emptyRecRaw)by(apply(loaded B.emptyRecRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exfalso;exact(SourceEmptyIota.no_run next emptyRecName(toConstantVal B.emptyRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct (keep _ _ h_emptyRecName) hh hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisFalse).
    { eapply(SourceBasisFacts.present env whole BasisFalse B.falseRecRaw);
        [cbn[SourceBasisStage.declarations B.natBasis];right;left;reflexivity|eexists;exact hfind]. }
    assert(h_falseRecName:Env_find env falseRecName=Some B.falseRecRaw)by(apply(loaded B.falseRecRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exfalso;exact(SourceEmptyIota.no_run next falseRecName(toConstantVal B.falseRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct (keep _ _ h_falseRecName) hh hr).
Qed.
End Iota.
End SourceBasisRecursorEvidence.
Print Assumptions SourceBasisRecursorEvidence.entry.
