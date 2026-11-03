(** Full Quot.lift reduction through actual hereditary checker recursion.
    Successful major fabrication uses lower-fuel infer-only/whnf proofs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics Frontend
  BasisSyntax BlockInstall CoreReduction CoreKnot MajorPreparation SourceClaims
  QuotIotaExecution SourceMajorVerified SourceQuotPreparedReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotKnotReduction.
Import BlockInstallation CoreReduction CoreKnot.
Module B:=BasisSyntax.
Module Q:=Quotients.
Section Knot.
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
Variable(coreMode:CheckMode)(limit:nat).
Hypothesis infer_calls:forall fuel d e T,fuel<=limit ->
  infer(pureKnot coreMode fuel)env d e=ret T ->SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls:forall fuel d a b,fuel<=limit ->
  defeq(pureKnot coreMode fuel)env d a b=ret true ->SourceClaims.DefEq env m phi d a b.
Hypothesis io_calls:forall fuel d e T,fuel<=limit ->
  inferIO(pureKnot coreMode fuel)env d e=ret T ->SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls:forall fuel d a b,fuel<=limit ->
  whnf(pureKnot coreMode fuel)env d a=ret b ->SourceClaims.Red env m phi d a b.
Theorem lift : forall fuel mode d u v A R D f h major reduct,
  fuel<=limit ->verifiedChecks mode=true ->
  MajorPreparation.runIota mode(majorCalls(pureKnot coreMode fuel))env d
    (mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])=ret(Some reduct) ->
  SourceClaims.Red env m phi d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])reduct.
Proof.
  intros fuel mode d u v A R D f h major reduct hf hv hr.
  eapply(@SourceQuotPreparedReduction.lift V C M H env m phi find_quot find_mk find_eq find_lift
    find_ind find_sound val_mk val_lift(majorCalls(pureKnot coreMode fuel))mode d).
  - intros e T he;exact(infer_calls fuel d e T hf he).
  - intros a b he;exact(defeq_calls fuel d a b hf he).
  - intros a b he;eapply SourceMajorVerified.prepare;
      [exact io_calls|exact whnf_calls|exact hf|exact hv| |exact he].
    intros rl [<-|[]];reflexivity.
  - exact hv.
  - exact hr.
Qed.
End Knot.
End SourceQuotKnotReduction.
Print Assumptions SourceQuotKnotReduction.lift.
