(** Discharge both quotient cases of the actual source iota dispatcher. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics Frontend
  BasisSyntax BlockInstall CoreReduction CoreKnot MajorPreparation SourceClaims SourceKnot
  SourceQuotRunShapes SourceQuotKnotReduction SourceQuotIndPreparedReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotDispatch.
Import BlockInstallation CoreReduction CoreKnot.
Module B:=BasisSyntax.
Module Q:=Quotients.
Section Dispatch.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_quot:Env_find env quotName=Some B.quotRaw.
Hypothesis find_mk:Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_eq:Env_find env eqName=Some eqCI.
Hypothesis find_lift:Env_find env quotLiftName=Some B.quotLiftStored.
Hypothesis find_ind:Env_find env quotIndName=Some B.quotIndStored.
Hypothesis find_sound:Env_find env quotSoundName=Some B.quotSoundRaw.
Hypothesis val_mk:forall psi,em_cval m quotMkName psi=@Q.quotMkV V C M H(psi uParamName).
Hypothesis val_lift:forall psi,em_cval m quotLiftName psi=@Q.quotLiftV V C M H(psi uParamName)(psi vParamName).
Hypothesis val_ind:forall psi,em_cval m quotIndName psi=@Q.quotIndV V C M.
Theorem quotient : forall fuel mode,
  verifiedChecks mode=true ->
  (forall k mode',k<=fuel ->verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' k)) ->
  forall d e reduct c us,
    getAppFn e=EConst c us ->(c=quotLiftName \/ c=quotIndName) ->
    MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d e=ret(Some reduct) ->
    SourceClaims.Red env m phi d e reduct.
Proof.
  intros fuel mode hv lower d e reduct c us hh[hc|hc]hr;subst c.
  - destruct(SourceQuotRunShapes.lift env mode(majorCalls(pureKnot mode fuel))d e reduct us
      find_lift hh hr)as[u[v[A[R[D[f[h[major he]]]]]]]];subst e.
    eapply(@SourceQuotKnotReduction.lift V C M H env m phi find_quot find_mk find_eq find_lift find_ind
      find_sound val_mk val_lift mode fuel).
    + intros k depth x T hk hx;exact(SourceKnot.infer_sound env m phi _ (lower k mode hk hv)depth x T hx).
    + intros k depth a b hk hx;exact(SourceKnot.defeq_sound env m phi _ (lower k mode hk hv)depth a b hx).
    + intros k depth x T hk hx;exact(SourceKnot.io_sound env m phi _ (lower k mode hk hv)depth x T hx).
    + intros k depth a b hk hx;exact(SourceKnot.whnf_sound env m phi _ (lower k mode hk hv)depth a b hx).
    + apply Nat.le_refl.
    + exact hv.
    + exact hr.
  - destruct(SourceQuotRunShapes.induction env mode(majorCalls(pureKnot mode fuel))d e reduct us
      find_ind hh hr)as[u[A[R[motive[f[major he]]]]]];subst e.
    eapply(@SourceQuotIndPreparedReduction.actual V C M H env m phi find_mk find_ind val_ind mode fuel).
    + intros k depth x T hk hx;exact(SourceKnot.io_sound env m phi _ (lower k mode hk hv)depth x T hx).
    + intros k depth a b hk hx;exact(SourceKnot.whnf_sound env m phi _ (lower k mode hk hv)depth a b hx).
    + apply Nat.le_refl.
    + exact hv.
    + exact hr.
Qed.
End Dispatch.
End SourceQuotDispatch.
Print Assumptions SourceQuotDispatch.quotient.
