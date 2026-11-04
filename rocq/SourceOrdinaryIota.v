(** All retained basis iota cases after ordinary declaration growth. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BasisSyntax
  BlockInstall CoreReduction CoreKnot MajorPreparation IotaRunFacts SourceClaims SourceKnot
  SourceBasisEnvironment EnvironmentGrowth SourceOrdinaryShape SourceNatKnotReduction SourceQuotDispatch SourceEqReduction SourceEmptyIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOrdinaryIota.
Import BlockInstallation CoreReduction CoreKnot.
Module B:=BasisSyntax.
Module BE:=SourceBasisEnvironment.
Section Iota.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env).
Hypothesis growth:EnvironmentGrowth.Grows BE.env(em_cval(@BE.model V C M H))env(em_cval m).
Hypothesis shape:SourceOrdinaryShape.OnlyBasisData env.
Lemma lookup : forall c ci,Env_find BE.env c=Some ci ->Env_find env c=Some ci.
Proof. intros c ci hf;exact(proj1(EnvironmentGrowth.grows_find_value growth c hf)). Qed.
Lemma value : forall c ci,Env_find BE.env c=Some ci ->forall phi,
  em_cval m c phi=em_cval(@BE.model V C M H)c phi.
Proof. intros c ci hf;exact(proj2(EnvironmentGrowth.grows_find_value growth c hf)). Qed.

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
  destruct(SourceOrdinaryShape.recursors env shape c cv mi rp rules hfind)as[hc|[hc|[hc|[hc|[hc|hc]]]]];subst c.
  - exact(@SourceQuotDispatch.quotient V C M H env m phi (lookup quotName B.quotRaw eq_refl) (lookup quotMkName B.quotMkRaw eq_refl) (lookup eqName B.eqRaw eq_refl) (lookup quotLiftName B.quotLiftStored eq_refl) (lookup quotIndName B.quotIndStored eq_refl) (lookup quotSoundName B.quotSoundRaw eq_refl)
      (fun psi=>eq_trans(value quotMkName B.quotMkRaw eq_refl psi)(@BE.quot_mk_value V C M H psi))(fun psi=>eq_trans(value quotLiftName B.quotLiftStored eq_refl psi)(@BE.quot_lift_value V C M H psi))(fun psi=>eq_trans(value quotIndName B.quotIndStored eq_refl psi)(@BE.quot_ind_value V C M H psi))
      fuel mode hv lower d e reduct quotIndName us hh(or_intror eq_refl)hr).
  - exact(@SourceQuotDispatch.quotient V C M H env m phi (lookup quotName B.quotRaw eq_refl) (lookup quotMkName B.quotMkRaw eq_refl) (lookup eqName B.eqRaw eq_refl) (lookup quotLiftName B.quotLiftStored eq_refl) (lookup quotIndName B.quotIndStored eq_refl) (lookup quotSoundName B.quotSoundRaw eq_refl)
      (fun psi=>eq_trans(value quotMkName B.quotMkRaw eq_refl psi)(@BE.quot_mk_value V C M H psi))(fun psi=>eq_trans(value quotLiftName B.quotLiftStored eq_refl psi)(@BE.quot_lift_value V C M H psi))(fun psi=>eq_trans(value quotIndName B.quotIndStored eq_refl psi)(@BE.quot_ind_value V C M H psi))
      fuel mode hv lower d e reduct quotLiftName us hh(or_introl eq_refl)hr).
  - exact(@SourceNatKnotReduction.dispatch V C M H env m phi (lookup natName B.natRaw eq_refl) (lookup natZeroName B.natZeroRaw eq_refl) (lookup natSuccName B.natSuccRaw eq_refl) (lookup natRecName B.natRecRaw eq_refl)
      (fun psi=>eq_trans(value natName B.natRaw eq_refl psi)(@BE.nat_value V C M H psi))(fun psi=>eq_trans(value natZeroName B.natZeroRaw eq_refl psi)(@BE.zero_value V C M H psi))(fun psi=>eq_trans(value natSuccName B.natSuccRaw eq_refl psi)(@BE.succ_value V C M H psi))(fun psi=>eq_trans(value natRecName B.natRecRaw eq_refl psi)(@BE.nat_rec_value V C M H psi))
      fuel mode hv lower d e reduct us hh hr).
  - exact(@SourceEqReduction.dispatch V C M H env m phi (lookup eqName B.eqRaw eq_refl) (lookup eqReflName B.eqReflRaw eq_refl) (lookup eqRecName B.eqRecStored eq_refl)
      (fun psi=>eq_trans(value eqName B.eqRaw eq_refl psi)(@BE.eq_value V C M H psi))(fun psi=>eq_trans(value eqReflName B.eqReflRaw eq_refl psi)(@BE.refl_value V C M H psi))(fun psi=>eq_trans(value eqRecName B.eqRecStored eq_refl psi)(@BE.eq_rec_value V C M H psi))
      mode(majorCalls(pureKnot mode fuel))d e reduct us hh hr).
  - exfalso;exact(SourceEmptyIota.no_run env emptyRecName(toConstantVal B.emptyRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct (lookup emptyRecName B.emptyRecRaw eq_refl) hh hr).
  - exfalso;exact(SourceEmptyIota.no_run env falseRecName(toConstantVal B.falseRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct (lookup falseRecName B.falseRecRaw eq_refl) hh hr).
Qed.
End Iota.
End SourceOrdinaryIota.
Print Assumptions SourceOrdinaryIota.reduction.
