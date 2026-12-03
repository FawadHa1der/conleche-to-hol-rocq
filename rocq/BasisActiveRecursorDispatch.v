(** Only active stored recursors need basis classification. Fresh bare
    recursor signatures have no rules, so the actual iota body cannot fire
    them. This allows checking generated RHS terms in their real temporary
    signature environment without assuming those RHS reduction laws. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BasisSyntax
  BlockInstall CoreReduction CoreKnot MajorPreparation IotaRunFacts SourceClaims SourceKnot
  SourceBasisEnvironment SourceBasisStage SourceBasisFacts SourceOrdinaryShape SourceNatKnotReduction SourceQuotDispatch SourceEqReduction SourceEmptyIota.
Import ListNotations.
Unset Implicit Arguments.
Module BasisActiveRecursorDispatch.
Import BlockInstallation CoreReduction CoreKnot.
Module B:=BasisSyntax.
Module BE:=SourceBasisEnvironment.
Definition Recursors env:=forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->rules<>[]->
  Env_find BE.env c=Some(CIRec cv mi rp rules).
Lemma basis_backed:forall env,SourceOrdinaryShape.OnlyBasisData env->Recursors env.
Proof. intros env hs c cv mi rp rules hf hn;exact(hs c _ hf eq_refl). Qed.
Section Iota.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env).
Hypothesis recursors:Recursors env.
Hypothesis whole:SourceBasisFacts.Whole env.
Hypothesis quot_eq:SourceBasisFacts.Loaded env BasisQuot ->SourceBasisFacts.Loaded env BasisEq.
Hypothesis agreement:forall c ci,Env_find env c=Some ci ->Env_find BE.env c=Some ci ->forall phi,
  em_cval m c phi=em_cval(@BE.model V C M H)c phi.
Lemma value : forall c ci,Env_find env c=Some ci ->Env_find BE.env c=Some ci ->forall phi,
  em_cval m c phi=em_cval(@BE.model V C M H)c phi.
Proof. exact agreement. Qed.

Theorem reduction : forall fuel mode phi,
  verifiedChecks mode=true ->
  (forall k mode',k<=fuel ->verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' k)) ->
  forall d e reduct,MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d e=ret(Some reduct) ->
    SourceClaims.Red env m phi d e reduct.
Proof.
  intros fuel mode phi hv lower d e reduct hr.
  destruct(IotaRunFacts.iota_success mode(MajorPreparation.fullOps(majorCalls(pureKnot mode fuel)))
    (MajorPreparation.prepareMajor mode(majorCalls(pureKnot mode fuel)))env d e reduct hr)
    as(c&us&cv&mi&rp&rules&prepared&hh&hfind&rest).
  assert(hactive:rules<>[]).
  { intro he;subst rules;destruct rest as[_[_[_[_ hprepared]]]].
    destruct(IotaRunFacts.prepared_success mode(MajorPreparation.fullOps(majorCalls(pureKnot mode fuel)))
      env d cv mi rp [] us(getAppArgs e)prepared reduct hprepared)
      as[cj[usj[cvj[np[nf[rl[_[_[hselected more]]]]]]]]].
    discriminate. }
  destruct(BE.recursors c cv mi rp rules(recursors c cv mi rp rules hfind hactive))as[hc|[hc|[hc|[hc|[hc|hc]]]]];subst c.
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
    exact(@SourceQuotDispatch.quotient V C M H env m phi h_quotName h_quotMkName h_eqName h_quotLiftName h_quotIndName h_quotSoundName
      (fun psi=>eq_trans(value quotMkName B.quotMkRaw h_quotMkName eq_refl psi)(@BE.quot_mk_value V C M H psi))(fun psi=>eq_trans(value quotLiftName B.quotLiftStored h_quotLiftName eq_refl psi)(@BE.quot_lift_value V C M H psi))(fun psi=>eq_trans(value quotIndName B.quotIndStored h_quotIndName eq_refl psi)(@BE.quot_ind_value V C M H psi))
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
    exact(@SourceQuotDispatch.quotient V C M H env m phi h_quotName h_quotMkName h_eqName h_quotLiftName h_quotIndName h_quotSoundName
      (fun psi=>eq_trans(value quotMkName B.quotMkRaw h_quotMkName eq_refl psi)(@BE.quot_mk_value V C M H psi))(fun psi=>eq_trans(value quotLiftName B.quotLiftStored h_quotLiftName eq_refl psi)(@BE.quot_lift_value V C M H psi))(fun psi=>eq_trans(value quotIndName B.quotIndStored h_quotIndName eq_refl psi)(@BE.quot_ind_value V C M H psi))
      fuel mode hv lower d e reduct quotLiftName us hh(or_introl eq_refl)hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisNat).
    { eapply(SourceBasisFacts.present env whole BasisNat B.natRecRaw);
        [cbn[SourceBasisStage.declarations B.natBasis];right;right;right;left;reflexivity|eexists;exact hfind]. }
    assert(h_natName:Env_find env natName=Some B.natRaw)by(apply(loaded B.natRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_natZeroName:Env_find env natZeroName=Some B.natZeroRaw)by(apply(loaded B.natZeroRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_natSuccName:Env_find env natSuccName=Some B.natSuccRaw)by(apply(loaded B.natSuccRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_natRecName:Env_find env natRecName=Some B.natRecRaw)by(apply(loaded B.natRecRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exact(@SourceNatKnotReduction.dispatch V C M H env m phi h_natName h_natZeroName h_natSuccName h_natRecName
      (fun psi=>eq_trans(value natName B.natRaw h_natName eq_refl psi)(@BE.nat_value V C M H psi))(fun psi=>eq_trans(value natZeroName B.natZeroRaw h_natZeroName eq_refl psi)(@BE.zero_value V C M H psi))(fun psi=>eq_trans(value natSuccName B.natSuccRaw h_natSuccName eq_refl psi)(@BE.succ_value V C M H psi))(fun psi=>eq_trans(value natRecName B.natRecRaw h_natRecName eq_refl psi)(@BE.nat_rec_value V C M H psi))
      fuel mode hv lower d e reduct us hh hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisEq).
    { eapply(SourceBasisFacts.present env whole BasisEq B.eqRecStored);
        [cbn[SourceBasisStage.declarations B.natBasis];right;right;left;reflexivity|eexists;exact hfind]. }
    assert(h_eqName:Env_find env eqName=Some B.eqRaw)by(apply(loaded B.eqRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_eqReflName:Env_find env eqReflName=Some B.eqReflRaw)by(apply(loaded B.eqReflRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    assert(h_eqRecName:Env_find env eqRecName=Some B.eqRecStored)by(apply(loaded B.eqRecStored);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exact(@SourceEqReduction.dispatch V C M H env m phi h_eqName h_eqReflName h_eqRecName
      (fun psi=>eq_trans(value eqName B.eqRaw h_eqName eq_refl psi)(@BE.eq_value V C M H psi))(fun psi=>eq_trans(value eqReflName B.eqReflRaw h_eqReflName eq_refl psi)(@BE.refl_value V C M H psi))(fun psi=>eq_trans(value eqRecName B.eqRecStored h_eqRecName eq_refl psi)(@BE.eq_rec_value V C M H psi))
      mode(majorCalls(pureKnot mode fuel))d e reduct us hh hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisEmpty).
    { eapply(SourceBasisFacts.present env whole BasisEmpty B.emptyRecRaw);
        [cbn[SourceBasisStage.declarations B.natBasis];right;left;reflexivity|eexists;exact hfind]. }
    assert(h_emptyRecName:Env_find env emptyRecName=Some B.emptyRecRaw)by(apply(loaded B.emptyRecRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exfalso;exact(SourceEmptyIota.no_run env emptyRecName(toConstantVal B.emptyRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct h_emptyRecName hh hr).
  - assert(loaded:SourceBasisFacts.Loaded env BasisFalse).
    { eapply(SourceBasisFacts.present env whole BasisFalse B.falseRecRaw);
        [cbn[SourceBasisStage.declarations B.natBasis];right;left;reflexivity|eexists;exact hfind]. }
    assert(h_falseRecName:Env_find env falseRecName=Some B.falseRecRaw)by(apply(loaded B.falseRecRaw);cbn[SourceBasisStage.declarations B.natBasis];repeat(first[left;reflexivity|right])).
    exfalso;exact(SourceEmptyIota.no_run env falseRecName(toConstantVal B.falseRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct h_falseRecName hh hr).
Qed.
End Iota.
End BasisActiveRecursorDispatch.
Print Assumptions BasisActiveRecursorDispatch.reduction.
