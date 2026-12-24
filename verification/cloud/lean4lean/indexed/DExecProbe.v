(** Exact observational quotient for all left-comb trials, including
    arbitrary fuel, both bits and the entire environment on success. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require DLeafSub DExecLevel ShapeCompare DExecFrontSort DExecFrontExpect DLeafDecl.
From Joint Require DExecTarget DExecPre.
From Joint Require Import DExecAlphaBase DExecInfer.
From Joint Require DExecRaw DExecSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory DLeafHistory DExecSubmit DExecPublic.
From Joint Require DLeafExact DExecRun DExecAlphaRange.
From Joint Require DExecCross DLeafApart DExecBridge DLeafHistoryApart GateAdmit.
From Joint Require Import DExecMixed DLeafHistoryApart.


From Joint Require Import DExecMixAdmit DExecSpectrum DExecAlphaSharp.
From Joint Require DExecCell.

From Joint Require Import DExecLeft.

Definition trial n k c j u d f :=
  admit f ds (request opaque (comb n) u k c j c d).

Lemma reply n k c j u d f :
  trial n k c j u d f =
    if cutoff n u k c d <=? f then
      if DExecCross.same (comb n) u c d
      then Accept (put opaque u d (comb n) k c j c)
      else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  unfold trial. rewrite admission by discriminate.
  rewrite threshold. unfold matches. rewrite Bool.eqb_reflx. reflexivity.
Qed.

Lemma miss n c u d : n <> left_depth u ->
  DExecCross.same (comb n) u c d = false.
Proof.
  intro ne. destruct (DExecCross.same (comb n) u c d) eqn:q;[|reflexivity].
  apply DExecCross.agreement in q as [<- _]. pose proof (left n). lia.
Qed.

Theorem left_probe n c j u d :
  trial n n c j u d (base n) =
    if n =? left_depth u then Decline OutOfFuel else Reject TypeMismatch.
Proof.
  rewrite reply. unfold cutoff.
  destruct (Nat.eqb_spec n (left_depth u)) as [e|ne].
  - destruct (Nat.leb_spec (base n + n + (if Bool.eqb c d then 3 else 1)) (base n));
      [destruct (Bool.eqb c d);lia|reflexivity].
  - rewrite miss by exact ne.
    match goal with
    | |- (if ?x <=? base n then _ else _) = _ =>
        rewrite (proj2 (Nat.leb_le x (base n)) ltac:(unfold base;lia))
    end. reflexivity.
Qed.

Theorem fibre_probe n c j u d :
  trial n n c j u d (base n+n+1) =
    if (n =? left_depth u) && Bool.eqb c d then Decline OutOfFuel else Reject TypeMismatch.
Proof.
  rewrite reply. unfold cutoff.
  destruct (Nat.eqb_spec n (left_depth u)) as [e|ne].
  - destruct (Bool.eqb c d) eqn:bit.
    + destruct (Nat.leb_spec (base n + n + 3) (base n+n+1));[lia|reflexivity].
    + rewrite Nat.leb_refl. destruct (DExecCross.same (comb n) u c d) eqn:q;[|reflexivity].
      apply DExecCross.agreement in q as [_ <-]. now rewrite Bool.eqb_reflx in bit.
  - rewrite miss by exact ne.
    match goal with
    | |- (if ?x <=? base n+n+1 then _ else _) = _ =>
        rewrite (proj2 (Nat.leb_le x (base n+n+1)) ltac:(unfold base;lia))
    end. reflexivity.
Qed.

Theorem shape_probe n c j u d :
  (exists out, trial n n c j u d (base n+n+3) = Accept out) <->
  comb n = u /\ c = d.
Proof.
  rewrite reply. unfold cutoff.
  assert (hi : (if n =? left_depth u then base n+n+(if Bool.eqb c d then 3 else 1)
    else Nat.max (Nat.max (base n) (n-5)) (Nat.min (n+5) (7+left_depth u))) <= base n+n+3).
  { unfold base. destruct (n =? left_depth u), (Bool.eqb c d);lia. }
  rewrite (proj2 (Nat.leb_le _ _) hi),<-DExecCross.agreement.
  destruct (DExecCross.same (comb n) u c d);split;
    try (intros [out bad];discriminate);try discriminate;auto;eauto.
Qed.

Definition indistinguishable u d v e :=
  forall n k c j f, trial n k c j u d f = trial n k c j v e f.

Theorem quotient u d v e :
  indistinguishable u d v e <->
    left_depth u = left_depth v /\ d=e /\
    (comb (left_depth u) = u <-> comb (left_depth v) = v).
Proof.
  split.
  - intro same. set (n := left_depth u).
    assert (l : n = left_depth v).
    { pose proof (same n n d 0 (base n)) as h.
      rewrite !left_probe, (proj2 (Nat.eqb_eq n (left_depth u)) eq_refl) in h.
      destruct (Nat.eqb_spec n (left_depth v));[assumption|discriminate]. }
    assert (bit : d=e).
    { pose proof (same n n d 0 (base n+n+1)) as h.
      rewrite !fibre_probe,<-l,(proj2 (Nat.eqb_eq n (left_depth u)) eq_refl),
        Nat.eqb_refl,Bool.eqb_reflx in h.
      destruct (Bool.eqb_spec d e);[assumption|discriminate]. }
    split;[exact l|]. split;[exact bit|]. subst e. rewrite <-l.
    pose proof (shape_probe n d 0 u d) as h.
    rewrite (same n n d 0),shape_probe in h. unfold n in *. tauto.
  - intros [l [<- alike]] n k c j f.
    rewrite !reply. unfold cutoff. rewrite l.
    destruct (DExecCross.same (comb n) u c d) eqn:a,
      (DExecCross.same (comb n) v c d) eqn:b;[| | |reflexivity].
    + apply DExecCross.agreement in a as [<- _],b as [<- _]. reflexivity.
    + apply DExecCross.agreement in a as [<- <-].
      pose proof (proj2 (left n)) as h. rewrite h in l, alike. rewrite <-l in alike.
      assert (z : comb n = v) by (apply alike;reflexivity).
      rewrite <-z,DExecTarget.self,Bool.eqb_reflx in b. discriminate.
    + apply DExecCross.agreement in b as [<- <-].
      pose proof (proj2 (left n)) as h. rewrite h in l,alike. rewrite l in alike.
      assert (z : comb n = u) by (apply alike;reflexivity).
      rewrite <-z,DExecTarget.self,Bool.eqb_reflx in a. discriminate.
Qed.

Print Assumptions reply.
Print Assumptions miss.
Print Assumptions left_probe.
Print Assumptions fibre_probe.
Print Assumptions shape_probe.
Print Assumptions quotient.
