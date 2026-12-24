(** The finite prediction in tests/BodyTrial.v for routes 0..3,
    proved without bounds on fuel, depth or wrapper count. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations.
From Joint Require Import Singleton LimitDecl LimitGate PrefixMatchAlias
  BodyChecks BodyConvertedChecks CrossBase BodyCalc ZeroFuel BinderFuel BinderFuelBase BinderFuelPi.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition threshold d k j (ok:bool) :=
  if easy d j ok then Nat.max 2 (S k)
  else k + Nat.max (if ok then Nat.max 4 (2+count d) else 7)
                   (j + (if count d =? 0 then 4 else 3)).

Definition verdict d k j (ok:bool) :=
  if ok then Accept (returned d k j true) else Reject TypeMismatch.

Lemma charge_identity d k j ok : easy d j ok = false ->
  threshold d k j ok = S (k + fee d j ok).
Proof.
  intro h. unfold threshold,fee,charge,expose. rewrite h.
  destruct ok, (count d =? 0); lia.
Qed.

Lemma thresholds d k j ok :
  Nat.max 2 (S k) <= threshold d k j ok /\
  reflexive_fee k <= Nat.max 2 (S k).
Proof.
  unfold threshold,reflexive_fee.
  destruct (easy d j ok), (k <=? 118), ok;lia.
Qed.

Lemma ending_at d k j ok f : Nat.max 2 (S k) <= f ->
  ending d k j ok f =
  if threshold d k j ok <=? f then verdict d k j ok else Decline OutOfFuel.
Proof.
  intro h. unfold ending.
  destruct (easy d j ok) eqn:e.
  - destruct d,ok,j;try discriminate.
    change (header Direct k 0 true) with (inferred k true).
    rewrite reflexive_total.
    pose proof (proj2 (thresholds Direct k 0 true)).
    unfold threshold. rewrite e.
    destruct (Nat.leb_spec (reflexive_fee k) f), (Nat.leb_spec (Nat.max 2 (S k)) f);
      try lia;reflexivity.
  - rewrite hard_total,charge_identity by exact e.
    destruct (S (k + fee d j ok) <=? f),ok;reflexivity.
Qed.

Theorem admission d k j ok f :
  admit f env (example d k j ok) =
  if threshold d k j ok <=? f then verdict d k j ok else Decline OutOfFuel.
Proof.
  rewrite reduce. destruct (Nat.leb_spec (Nat.max 2 (S k)) f); [now apply ending_at|].
  pose proof (proj1 (thresholds d k j ok)).
  destruct (Nat.leb_spec (threshold d k j ok) f); [lia|reflexivity].
Qed.

Theorem accepted_iff d k j ok f out :
  admit f env (example d k j ok) = Accept out <->
  ok = true /\ threshold d k j ok <= f /\ out = returned d k j true.
Proof.
  rewrite admission. unfold verdict.
  destruct (Nat.leb_spec (threshold d k j ok) f),ok;split.
  all: try (intros [x [y ->]]; try discriminate; try lia;reflexivity).
  all: intro x;inversion x;auto.
Qed.

Theorem rejected_iff d k j ok f err :
  admit f env (example d k j ok) = Reject err <->
  ok = false /\ threshold d k j ok <= f /\ err = TypeMismatch.
Proof.
  rewrite admission. unfold verdict.
  destruct (Nat.leb_spec (threshold d k j ok) f),ok;split.
  all: try (intros [x [y ->]]; try discriminate; try lia;reflexivity).
  all: intro x;inversion x;auto.
Qed.

(** On a correctly indexed body any nonempty wrapper stack gains a
    unit of fuel from either one or two added alias declarations.
    On the crossed control the same gain begins at four wrappers. *)
Theorem alias_gain k j :
  threshold Direct k (S j) true = S (threshold ViaP k (S j) true) /\
  threshold ViaP k (S j) true = threshold ViaQ k (S j) true /\
  threshold Direct k j false = threshold ViaP k j false + (if 4 <=? j then 1 else 0) /\
  threshold ViaP k j false = threshold ViaQ k j false.
Proof.
  change (k + Nat.max 4 (S j + 4) = S (k + Nat.max 4 (S j + 3)) /\
    k + Nat.max 4 (S j + 3) = k + Nat.max 4 (S j + 3) /\
    k + Nat.max 7 (j + 4) = k + Nat.max 7 (j + 3) + (if 4 <=? j then 1 else 0) /\
    k + Nat.max 7 (j + 3) = k + Nat.max 7 (j + 3)).
  destruct (Nat.leb_spec 4 j);lia.
Qed.

Theorem separation k j :
  let f := threshold ViaP k (S j) true in
  admit f env (example Direct k (S j) true) = Decline OutOfFuel /\
  admit f env (example ViaP k (S j) true) = Accept (returned ViaP k (S j) true) /\
  admit f env (example ViaQ k (S j) true) = Accept (returned ViaQ k (S j) true).
Proof.
  cbv zeta. repeat rewrite admission.
  destruct (alias_gain k j) as [e [p _]]. rewrite e, <- p,Nat.leb_refl.
  destruct (Nat.leb_spec (S (threshold ViaP k (S j) true)) (threshold ViaP k (S j) true));
    [lia|repeat split].
Qed.

Print Assumptions charge_identity.
Print Assumptions thresholds.
Print Assumptions ending_at.
Print Assumptions admission.
Print Assumptions accepted_iff.
Print Assumptions rejected_iff.
Print Assumptions alias_gain.
Print Assumptions separation.
