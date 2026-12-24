(** A query separating any one edited input must isolate its
    support and its unique winner, on the corresponding face. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.

Definition variant h k (t:tag) :=
  let '(b,(w,i)) := t in if b then outer h k w i else inner h k w i.

Definition candidate h k u :=
  u = base h k \/ exists t, In t (tickets h k) /\ u = variant h k t.

Definition detects h k (P:VEnv -> Prop) n (a:machine n) :=
  forall u, candidate h k u -> (run a u = true <-> P (env (h+k) u (out h k))).

Lemma scoped h k u : candidate h k u -> vlevel_wf (width h k) u.
Proof.
  intros [->|[[[] [w i]] [_ ->]]].
  - exact (proj1 (formed_all h k [] 0)).
  - exact (proj1 (proj2 (formed_all h k w i))).
  - exact (proj1 (proj2 (proj2 (formed_all h k w i)))).
Qed.

Lemma below h k t xs : val xs (variant h k t) <= val xs (base h k).
Proof. destruct t as [[] [w i]];[apply gap_outer|apply gap_inner]. Qed.

Definition sees h k t xs := val xs (variant h k t) <> val xs (base h k).

Lemma exterior h k w i xs : sees h k (true,(w,i)) xs ->
  code (width h k) xs=w /\ val xs (other (width h k) i)<val xs (peak (width h k)).
Proof.
  intro ne. apply changed_iff. intro eq. apply ne.
  unfold variant,outer,base,WindowWorld.change,WindowWorld.base,wrap. cbn [vlevel_eval].
  now rewrite eq.
Qed.

Lemma interior h k w i xs : sees h k (false,(w,i)) xs ->
  code h xs=w /\ val xs (other h i)<val xs (peak h).
Proof.
  intro ne. apply changed_iff. intro eq. apply ne.
  unfold variant,inner,base. cbn [vlevel_eval]. now rewrite eq.
Qed.

Lemma pack_both h k (qs:list (list nat)) :
  (forall w i v j xs, sees h k (true,(w,i)) xs -> sees h k (false,(v,j)) xs -> False) ->
  (forall t, In t (tickets h k) -> exists xs, In xs qs /\ sees h k t xs) ->
  length (tickets h k) <= length qs.
Proof.
  intro disjoint. apply (@pack _ _ (sees h k) _ (MarkerCount.distinct h k)).
  intros [[] [w i]] [[] [v j]] xs _ _ a b.
  - apply exterior in a as [<- e],b as [<- f].
    now rewrite (@WinnerLower.unique _ _ _ _ e f).
  - exfalso. exact (disjoint _ _ _ _ _ a b).
  - exfalso. exact (disjoint _ _ _ _ _ b a).
  - apply interior in a as [<- e],b as [<- f].
    now rewrite (@WinnerLower.unique _ _ _ _ e f).
Qed.

Print Assumptions scoped.
Print Assumptions below.
Print Assumptions exterior.
Print Assumptions interior.
Print Assumptions pack_both.
