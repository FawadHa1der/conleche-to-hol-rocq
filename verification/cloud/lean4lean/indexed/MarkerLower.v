(** The public output is identical across both sorts of edit.
    Optimal on this finite promise, necessary without a promise. *)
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
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation goal := WindowExactLower.goal.

Lemma repair h k t : In t (tickets h k) ->
  exists xs, leap (variant h k t) (out h k) (S (width h k)) xs.
Proof.
  destruct t as [[] [w i]];intro m;apply MarkerCount.listed in m.
  - exact (@MarkerRepair.repair_outer h k w i m).
  - exact (@MarkerRepair.repair_inner h k w i m).
Qed.

Lemma classify h k P : 0 < h -> goal h k P ->
  ~P (env (h+k) (base h k) (out h k)) /\
  forall t, In t (tickets h k) -> P (env (h+k) (variant h k t) (out h k)).
Proof.
  intros pos choice. split.
  - pose proof (@critical h k _ pos (proj1 (formed_all h k [] 0)) (fun xs => le_n _)) as both.
    assert (no : ~exists xs, leap (base h k) (out h k) (S (width h k)) xs)
      by (intros [xs test];exact (@misses h k xs test)).
    destruct choice as [->| ->];cbv beta zeta in *;tauto.
  - intros t valid.
    assert (inset : candidate h k (variant h k t)) by (right;exists t;auto).
    pose proof (@critical h k _ pos (scoped inset) (below h k t)) as both.
    pose proof (@repair h k t valid) as yes.
    destruct choice as [->| ->];cbv beta zeta in *;tauto.
Qed.

Lemma necessary h k P n (a:machine n) :
  0 < h -> goal h k P -> detects h k P a -> amount h k <= n.
Proof.
  intros pos choice ok. rewrite <-(HiddenCount.size a (base h k)).
  unfold MarkerSplit.charge. rewrite <-MarkerCount.count.
  apply pack_both.
  - intros w i v j xs. exact (@MarkerRepair.separate h k w i v j xs).
  - intros t m. apply HiddenCount.separate.
    destruct (@classify h k P pos choice) as [no yes].
    assert (inset : candidate h k (variant h k t)) by (right;exists t;auto).
    intro eq. apply no, (ok _ (or_introl eq_refl)). rewrite <-eq. apply (ok _ inset),yes,m.
Qed.

Theorem hidden h k n (t:machine n) (P:VEnv -> Prop) :
  0 < h -> goal h k P ->
  (forall u, vlevel_wf (width h k) u -> (run t u = true <-> P (env (h+k) u (out h k)))) ->
  amount h k <= n.
Proof.
  intros pos choice ok. apply (@necessary h k P n t pos choice).
  intros u candidate_u. apply ok,scoped,candidate_u.
Qed.

Theorem both h k n (t:strategy n) : 0 < h -> WinnerGame.solves (h+k) t ->
  amount h k <= n.
Proof.
  intros pos good. apply (@hidden h k n (WinnerGame.freeze t (out h k)) collapsed pos);[now left|].
  intros u wu. rewrite WinnerGame.frozen. apply good;[exact wu|].
  exact (proj2 (proj2 (proj2 (formed_all h k [] 0)))).
Qed.

Lemma batch h k ps : incl ps (tickets h k) ->
  exists qs, length qs = length ps /\
    forall t, In t ps -> exists xs, In xs qs /\ sees h k t xs.
Proof.
  induction ps as [|t ps ih];intro sub;[exists [];cbn;tauto|].
  destruct (@repair h k t (sub _ (or_introl eq_refl))) as [xs [lo hi]].
  destruct (ih ltac:(intros p a;apply sub;now right)) as [qs [n all]].
  exists (xs::qs). split;[cbn;now rewrite n|].
  intros r [<-|z].
  - exists xs. split;[now left|].
    intro same. apply (@misses h k xs). split;[now rewrite <-same|exact hi].
  - destruct (all r z) as [ys [a b]]. exists ys. split;[now right|assumption].
Qed.

Theorem optimum h k P n : 0 < h -> goal h k P ->
  ((exists t:machine n, detects h k P t) <-> amount h k <= n).
Proof.
  intros pos choice. split;[intros [t ok];exact (@necessary h k P n t pos choice ok)|].
  intro le. destruct (@batch h k (tickets h k) (incl_refl _)) as [qs [size tests]].
  rewrite MarkerCount.count in size. fold (MarkerSplit.charge h k) in size.
  assert (len : length (qs ++ repeat [] (n-amount h k)) = n)
    by (rewrite length_app,repeat_length;lia).
  rewrite <-len. exists (WindowExactLower.inspect _ (base h k) false).
  destruct (@classify h k P pos choice) as [no yes].
  intros u [->|[t [m ->]]];rewrite WindowExactLower.observed.
  - split;[intros [bad|[xs [_ diff]]];[discriminate|congruence]|tauto].
  - split;[intros _;now apply yes|].
    destruct (tests t m) as [xs [a b]]. intros _. right. exists xs.
    split;[apply in_app_iff;now left|assumption].
Qed.


Print Assumptions repair.
Print Assumptions classify.
Print Assumptions necessary.
Print Assumptions hidden.
Print Assumptions both.
Print Assumptions batch.
Print Assumptions optimum.
