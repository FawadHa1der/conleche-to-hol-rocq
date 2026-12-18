(* SPDX-License-Identifier: Apache-2.0
   A pure list witnessing replay supports the existing request and
   inference algorithms on the original terms, without renaming.
   The existence of such a list is proved in Prop. Executing the
   decision function takes that list as ordinary data and a certificate
   that it presents the source theory. *)
From Joint Require Import StrengthAsk StrengthDecSearch StratSynthesis
  PureMoreTransport PureMoreReplay.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Presents E ds := exists P, PureHistory P ds /\ Agree E P.

Lemma replay_presents E : Replay E -> exists ds, Presents E ds.
Proof.
  intro r. destruct (replay_history r) as (P & ds & ok & same).
  exists ds, P. exact (conj ok same).
Qed.

Lemma requested_mono E P U G q :
  IncludedTheory E P -> requested E U G q -> requested P U G q.
Proof.
  intros sub h. destruct q; simpl in *.
  - exact I.
  - destruct h as [t ok]. exists t. now apply sub.
  - destruct h as [u ok]. exists u. now apply sub.
  - now apply sub.
  - destruct h as [t ok]. exists t. now apply sub.
  - now apply sub.
Qed.

Lemma requested_iff E P U G q :
  SameTheory E P ->
  (VCtxWF E U G /\ requested E U G q <-> VCtxWF P U G /\ requested P U G q).
Proof.
  intros [forth back]. split; intros [good ok].
  - exact (conj (theory_context forth good) (requested_mono forth ok)).
  - exact (conj (theory_context back good) (requested_mono back ok)).
Qed.

Theorem presented_settles {E ds U G q} :
  Presents E ds ->
  Settles (fun n => requestRun ds n U G q) (VCtxWF E U G /\ requested E U G q).
Proof.
  intros [P [hist [_ same]]].
  apply (settles_iff (@requestRun_complete P ds U G q hist)).
  symmetry. exact (@requested_iff E P U G q same).
Qed.

Theorem presented_exact {E ds n U G q b} :
  Presents E ds -> requestRun ds n U G q = Some b ->
  (b = true <-> VCtxWF E U G /\ requested E U G q).
Proof.
  intro cert. exact (settles_sound (@presented_settles E ds U G q cert)
    (fun _ _ _ h le => requestRun_stable le h)).
Qed.

Definition presented_decide {E ds} (cert : Presents E ds) U G q :
  {VCtxWF E U G /\ requested E U G q} + {~ (VCtxWF E U G /\ requested E U G q)} :=
  settles_dec (@presented_settles E ds U G q cert)
    (fun _ _ _ h le => requestRun_stable le h).

Corollary replay_decidable E U G q :
  Replay E ->
  (VCtxWF E U G /\ requested E U G q) \/ ~ (VCtxWF E U G /\ requested E U G q).
Proof.
  intro r. destruct (replay_presents r) as [ds cert].
  destruct (presented_decide cert U G q); auto.
Qed.

Theorem presented_infer {E ds U G x} :
  Presents E ds ->
  Decides (fun n => pureInfer ds n U G x) (InfersType E U G x) (NotTypable E U G x).
Proof.
  intros [P [hist [_ same]]].
  destruct (@pureInfer_complete P ds U G x hist) as [o [k [answer stable]]].
  exists o, k. split; [|exact stable]. destruct o as [T|].
  - exact (proj2 (@requested_iff E P U G (CheckAt x T) same) answer).
  - intro good. exact (answer (proj1 (@requested_iff E P U G (CheckTerm x) same) good)).
Qed.

Theorem presented_infer_exact {E ds n U G x o} :
  Presents E ds -> pureInfer ds n U G x = Some o ->
  forall T, (exists A, o = Some A /\ VIsDefEqU E U G A T) <->
    VCtxWF E U G /\ VHasType E U G x T.
Proof.
  intros [P [hist [_ same]]] run T.
  change ((exists A, o = Some A /\ VIsDefEqU E U G A T) <->
      VCtxWF E U G /\ requested E U G (CheckAt x T)).
  rewrite (@requested_iff E P U G (CheckAt x T) same). cbn [requested].
  rewrite <- (pureInfer_exact hist run T).
  split; intros [A [eq ab]]; exists A; split; [exact eq| |exact eq|].
  - exact (@requested_mono E P U G (Convert A T) (proj1 same) ab).
  - exact (@requested_mono P E U G (Convert A T) (proj2 same) ab).
Qed.

Print Assumptions replay_presents.
Print Assumptions requested_iff.
Print Assumptions presented_settles.
Print Assumptions presented_exact.
Print Assumptions presented_decide.
Print Assumptions replay_decidable.
Print Assumptions presented_infer.
Print Assumptions presented_infer_exact.
