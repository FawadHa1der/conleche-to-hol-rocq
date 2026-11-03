(** All iota cases in the constructed sixteen-constant basis environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BasisSyntax
  BlockInstall CoreReduction CoreKnot MajorPreparation IotaRunFacts SourceClaims SourceKnot
  SourceBasisEnvironment SourceNatKnotReduction SourceQuotDispatch SourceEqReduction SourceEmptyIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisIota.
Import BlockInstallation CoreReduction CoreKnot.
Module B:=BasisSyntax.
Module BE:=SourceBasisEnvironment.
Section Iota.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Let m:=@BE.model V C M H.
Theorem reduction : forall fuel mode phi,
  verifiedChecks mode=true ->
  (forall k mode',k<=fuel ->verifiedChecks mode'=true ->SourceKnot.Sound BE.env m phi(pureKnot mode' k)) ->
  forall d e reduct,MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))BE.env d e=ret(Some reduct) ->
    SourceClaims.Red BE.env m phi d e reduct.
Proof.
  intros fuel mode phi hv lower d e reduct hr.
  destruct(IotaRunFacts.iota_success mode(MajorPreparation.fullOps(majorCalls(pureKnot mode fuel)))
    (MajorPreparation.prepareMajor mode(majorCalls(pureKnot mode fuel)))BE.env d e reduct hr)
    as(c&us&cv&mi&rp&rules&prepared&hh&hfind&rest).
  destruct(BE.recursors c cv mi rp rules hfind)as[hc|[hc|[hc|[hc|[hc|hc]]]]];subst c.
  - exact(@SourceQuotDispatch.quotient V C M H BE.env m phi eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
      (@BE.quot_mk_value V C M H)(@BE.quot_lift_value V C M H)(@BE.quot_ind_value V C M H)
      fuel mode hv lower d e reduct quotIndName us hh(or_intror eq_refl)hr).
  - exact(@SourceQuotDispatch.quotient V C M H BE.env m phi eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
      (@BE.quot_mk_value V C M H)(@BE.quot_lift_value V C M H)(@BE.quot_ind_value V C M H)
      fuel mode hv lower d e reduct quotLiftName us hh(or_introl eq_refl)hr).
  - exact(@SourceNatKnotReduction.dispatch V C M H BE.env m phi eq_refl eq_refl eq_refl eq_refl
      (@BE.nat_value V C M H)(@BE.zero_value V C M H)(@BE.succ_value V C M H)(@BE.nat_rec_value V C M H)
      fuel mode hv lower d e reduct us hh hr).
  - exact(@SourceEqReduction.dispatch V C M H BE.env m phi eq_refl eq_refl eq_refl
      (@BE.eq_value V C M H)(@BE.refl_value V C M H)(@BE.eq_rec_value V C M H)
      mode(majorCalls(pureKnot mode fuel))d e reduct us hh hr).
  - exfalso;exact(SourceEmptyIota.no_run BE.env emptyRecName(toConstantVal B.emptyRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct eq_refl hh hr).
  - exfalso;exact(SourceEmptyIota.no_run BE.env falseRecName(toConstantVal B.falseRecRaw)1 1 mode
      (majorCalls(pureKnot mode fuel))d e us reduct eq_refl hh hr).
Qed.
End Iota.
End SourceBasisIota.
Print Assumptions SourceBasisIota.reduction.
