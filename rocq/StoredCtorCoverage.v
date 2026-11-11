(** Constructor readings for every recorded block, preserved by exact
    declaration lookup growth and constructed separately at installation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  StoredLfpDatum StoredConstructorReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCtorCoverage.
Section Coverage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Definition Holds(env:Env)(blocks:list(StoredLfpDatum.Data V)):=
  forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Lemma empty:forall env,Holds env[].
Proof. intros env datum impossible;contradiction. Qed.
Lemma append:forall env left right,Holds env left->Holds env right->Holds env(left++right).
Proof. intros env left right hl hr datum member;apply in_app_iff in member as[member|member];auto. Qed.
Theorem extension:forall env next,
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->forall blocks,Holds env blocks->Holds next blocks.
Proof.
  intros env next growth blocks old datum member.
  exact(StoredConstructorReading.extension C M H datum env next growth(old datum member)).
Qed.
End Coverage.
End StoredCtorCoverage.
Print Assumptions StoredCtorCoverage.extension.
