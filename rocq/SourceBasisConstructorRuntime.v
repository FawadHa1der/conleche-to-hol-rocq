(** Exact runtime constructor shapes of the stored primitive families.
    Nat zero remains the empty set; Nat successor uses its real domain
    slots. Proposition-valued equality has no positive target instance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Access
  BasisSyntax StoredLfpDatum StoredZeroFamily StoredEqFamily StoredNatFamily StoredNatFits
  StoredConstructorRuntime StoredNatFibre SourceInstalledInvariant
  SourceBasisEnvironment SourceProjectionTypes SpineModel NatModel Omega.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisConstructorRuntime.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem zero:forall name level env cval,
  StoredConstructorRuntime.Holds C M H(StoredZeroFamily.datum C M name level)env cval.
Proof. intros name level env cval c inside j below;change(j<0)in below;lia. Qed.
Theorem equality:forall env cval,
  Env_find env eqReflName=Some BasisSyntax.eqReflRaw->
  StoredConstructorRuntime.Holds C M H(StoredEqFamily.datum C M H eqName eqReflName BasisSyntax.u)env cval.
Proof.
  intros env cval lookup c inside j below.
  assert(c=0)by(change(c<1)in inside;lia);subst c.
  assert(j=0)by(change(j<1)in below;lia);subst j.
  exists(toConstantVal BasisSyntax.eqReflRaw),2,0;split;[exact lookup|].
  intros theta us ps fs psi rho index arity params fields slots positive.
  exact(False_rect _ (positive eq_refl)).
Qed.
Variables(env:Env)(model:EnvModel env).
Hypothesis installed:SourceInstalledInvariant.Holds C M H env model.
Hypothesis zero_lookup:Env_find env natZeroName=Some BasisSyntax.natZeroRaw.
Hypothesis succ_lookup:Env_find env natSuccName=Some BasisSyntax.natSuccRaw.
Local Abbreviation natural:=(StoredNatFamily.datum C M natName natZeroName natSuccName).
Lemma zero_head:forall theta us,
  SourceProjectionTypes.head(em_cval model)env theta natZeroName us=P.empty C M.
Proof.
  intros theta us;unfold SourceProjectionTypes.head;cbn[interp];rewrite zero_lookup.
  rewrite(SourceInstalledInvariant.agreement C M H env model installed natZeroName BasisSyntax.natZeroRaw zero_lookup eq_refl).
  apply SourceBasisEnvironment.zero_value.
Qed.
Lemma succ_head:forall theta us,
  SourceProjectionTypes.head(em_cval model)env theta natSuccName us=@NatValues.natSuccV V C M H.
Proof.
  intros theta us;unfold SourceProjectionTypes.head;cbn[interp];rewrite succ_lookup.
  rewrite(SourceInstalledInvariant.agreement C M H env model installed natSuccName BasisSyntax.natSuccRaw succ_lookup eq_refl).
  apply SourceBasisEnvironment.succ_value.
Qed.
Theorem natural_runtime:StoredConstructorRuntime.Holds C M H natural env(em_cval model).
Proof.
  intros c inside j below;assert(c=0)by(change(c<1)in inside;lia);subst c.
  change(j<2)in below;destruct j as[|[|j]];[| |lia].
  - exists(toConstantVal BasisSyntax.natZeroRaw),0,0;split;[exact zero_lookup|].
    intros theta us ps fs psi rho index arity params fields slots positive sat indexMember value.
    apply length_zero_iff_nil in params,fields;subst ps fs.
    change(SourceProjectionTypes.head(em_cval model)env theta natZeroName us=P.empty C M).
    exact(zero_head theta us).
  - exists(toConstantVal BasisSyntax.natSuccRaw),0,1;split;[exact succ_lookup|].
    intros theta us ps fs psi rho index arity params fields slots positive sat indexMember value.
    apply length_zero_iff_nil in params;subst ps.
    destruct(StoredNatFits.length_one fs fields)as[n ->].
    change(SpineModel.Slots(SourceProjectionTypes.head(em_cval model)env theta natSuccName us)[n])in slots.
    change(P.mem C(app(SourceProjectionTypes.head(em_cval model)env theta natSuccName us)n)
      (P.app C M(StoredLfpDatum.carrier C M H natural psi rho 0)index))in value.
    change(app(SourceProjectionTypes.head(em_cval model)env theta natSuccName us)n=Ordinals.vsucc C n).
    rewrite succ_head in slots,value|-*.
    assert(nonpoint:@NatValues.natSuccV V C M H<>pt).
    { intro equal;pose proof(@NatValues.natSuccV_app V C M H(P.empty C M)(Ordinals.empty_mem_omega M H))as atZero.
      rewrite equal,app_pt in atZero;exact(StoredNatFibre.successor_nonpoint C M H(P.empty C M)(eq_sym atZero)). }
    assert(member:P.mem C n(Ordinals.omega C M)).
    { apply(@SpineModel.slot_domain V ST(@NatValues.natSuccV V C M H)n(Ordinals.omega C M)(fun _=>Ordinals.omega C M)
        (@NatValues.natSuccV_mem V C M H)nonpoint).
      inversion slots;subst;eauto 6. }
    change(app(@NatValues.natSuccV V C M H)n=Ordinals.vsucc C n).
    exact(@NatValues.natSuccV_app V C M H n member).
Qed.
End Basis.
End SourceBasisConstructorRuntime.
Print Assumptions SourceBasisConstructorRuntime.natural_runtime.
