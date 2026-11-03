(** Non-eta major preparation for the actual hereditary source recursion.
    The K/And branch uses its checked proof-point computation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  CoreReduction CoreKnot MajorPreparation SourceClaims SourceMajorPoint SourceMajorPreparation.
Unset Implicit Arguments.
Module SourceMajorVerified.
Import BlockInstallation CoreReduction CoreKnot.
Section Verified.
Context {V : Type} `{ST : SetTheory V}.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat)(coreMode:CheckMode)(limit:nat).
Hypothesis io_calls:forall fuel d e T,fuel<=limit ->
  inferIO(pureKnot coreMode fuel)env d e=ret T ->SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls:forall fuel d e e',fuel<=limit ->
  whnf(pureKnot coreMode fuel)env d e=ret e' ->SourceClaims.Red env m phi d e e'.
Theorem prepare : forall fuel mode d c rules major out,
  fuel<=limit ->verifiedChecks mode=true ->
  (forall rl,In rl rules ->rr_eta rl=false) ->
  MajorPreparation.prepareMajor mode(majorCalls(pureKnot coreMode fuel))env d c rules major=ret out ->
  SourceClaims.Red env m phi d major out.
Proof.
  intros fuel mode d c rules major out hf hm heta hrun.
  eapply SourceMajorPreparation.prepare_noneta;[|exact heta| |exact hrun].
  - intros a b h;exact(whnf_calls fuel d a b hf h).
  - intros tmaj e fab e' h;exact(SourceMajorPoint.fabrication env m phi coreMode limit
      io_calls whnf_calls fuel mode d tmaj e fab e' hf hm h).
Qed.
End Verified.
End SourceMajorVerified.
Print Assumptions SourceMajorVerified.prepare.
