(** Sharp adaptive cost for the reference and its single-winner edits.
    This yields lower bounds for unrestricted inputs and arbitrary
    interleaving of questions to both hidden operands. *)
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

Definition goal h k (P:VEnv -> Prop) :=
  P = collapsed \/ P = fun E => at_number E (S (S (width h k))).
Definition candidate h k u :=
  u = base h k \/ exists w i, In (w,i) (labels h k) /\ u = change h k w i.
Definition detects h k (P:VEnv -> Prop) n (t:machine n) :=
  forall u, candidate h k u -> (run t u = true <-> P (env (h+k) u (out h k))).

Lemma scoped h k u : candidate h k u -> vlevel_wf (width h k) u.
Proof.
  intros [->|[w [i [_ ->]]]].
  - exact (proj1 (formed_all h k [] 0)).
  - exact (proj1 (proj2 (formed_all h k w i))).
Qed.

Lemma classify h k P : 0 < h -> goal h k P ->
  ~P (env (h+k) (base h k) (out h k)) /\
  forall w i, In (w,i) (labels h k) -> P (env (h+k) (change h k w i) (out h k)).
Proof.
  intros pos choice. split.
  - pose proof (@critical h k _ pos (proj1 (formed_all h k [] 0)) (fun xs => le_n _)) as l.
    assert (no : ~exists xs, leap (base h k) (out h k) (S (width h k)) xs)
      by (intros [xs test];exact (@misses h k xs test)).
    destruct choice as [->| ->];cbv beta zeta in *;tauto.
  - intros w i valid. apply listed in valid as [len [win hit]].
    pose proof (@critical h k _ pos (proj1 (proj2 (formed_all h k w i))) (gap0 h k w i)) as r.
    pose proof (@repair h k w i len win hit) as yes.
    destruct choice as [->| ->];cbv beta zeta in *;tauto.
Qed.

Lemma necessary h k P n (t:machine n) :
  0 < h -> goal h k P -> detects h k P t -> charge h k <= n.
Proof.
  intros pos choice ok. rewrite <-(HiddenCount.size t (base h k)).
  apply (@WindowExactCount.many h k _ (fun w i xs => val xs (change h k w i) <> val xs (base h k))).
  - intros w i len win hit. apply separate.
    assert (m : In (w,i) (labels h k)) by (apply listed;auto).
    destruct (@classify h k P pos choice) as [no yes].
    assert (inset : candidate h k (change h k w i)) by (right;exists w,i;auto).
    intro eq. apply no, (ok _ (or_introl eq_refl)). rewrite <-eq. apply (ok _ inset),yes,m.
  - intros w i r j xs a b.
    assert (must : forall w i, val xs (change h k w i) <> val xs (base h k) ->
      code (width h k) xs = w /\ val xs (other (width h k) i) < val xs (peak (width h k))).
    { intros p j0 ne. apply changed_iff. intro eq. apply ne.
      unfold change,base,wrap. cbn [vlevel_eval]. now rewrite eq. }
    apply must in a as [<- e],b as [<- f]. split;[reflexivity|].
    exact (@WinnerLower.unique _ _ _ _ e f).
Qed.

Theorem hidden h k n (t:machine n) (P:VEnv -> Prop) :
  0 < h -> goal h k P ->
  (forall u, vlevel_wf (width h k) u -> (run t u = true <-> P (env (h+k) u (out h k)))) ->
  charge h k <= n.
Proof.
  intros pos choice ok. apply (@necessary h k P n t pos choice).
  intros u candidate_u. apply ok,scoped,candidate_u.
Qed.

Theorem both h k n (t:strategy n) : 0 < h -> WinnerGame.solves (h+k) t ->
  charge h k <= n.
Proof.
  intros pos good. apply (@hidden h k n (WinnerGame.freeze t (out h k)) collapsed pos);[now left|].
  intros u wu. rewrite WinnerGame.frozen. apply good;[exact wu|].
  exact (proj2 (proj2 (formed_all h k [] 0))).
Qed.

(** One fixed batch suffices for the finite promise. *)
Lemma batch h k ps : incl ps (labels h k) ->
  exists qs, length qs = length ps /\
    forall w i, In (w,i) ps ->
      exists xs, In xs qs /\ val xs (change h k w i) <> val xs (base h k).
Proof.
  induction ps as [|[w i] ps ih];intro sub;[exists [];cbn;tauto|].
  pose proof (sub _ (or_introl eq_refl)) as m. apply listed in m as [len [win hit]].
  destruct (@repair h k w i len win hit) as [xs [lo hi]].
  destruct (ih ltac:(intros p a;apply sub;now right)) as [qs [n all]].
  exists (xs::qs). split;[cbn;now rewrite n|].
  intros r j [eq|z].
  - injection eq as <- <-. exists xs. split;[now left|].
    intro same. apply (@misses h k xs). split;[now rewrite <-same|exact hi].
  - destruct (all r j z) as [ys [a b]]. exists ys. split;[now right|assumption].
Qed.

Fixpoint inspect (qs:list (list nat)) u seen : machine (length qs) :=
  match qs with
  | [] => stop seen
  | xs::rest => query xs (fun y => inspect rest u (seen || negb (val xs u =? y)))
  end.

Lemma fixed_batch qs u seen v : transcript (inspect qs u seen) v = qs.
Proof. revert seen. induction qs;intro seen;cbn;[reflexivity|now rewrite IHqs]. Qed.

Lemma observed qs u seen v : run (inspect qs u seen) v = true <->
  seen = true \/ exists xs, In xs qs /\ val xs v <> val xs u.
Proof.
  revert seen. induction qs as [|xs qs ih];intro seen.
  - cbn. firstorder.
  - cbn [inspect run In]. rewrite ih, orb_true_iff,negb_true_iff,Nat.eqb_neq.
    split.
    + intros [[s|ne]|[ys [m diff]]];[now left| |].
      * right. exists xs. split;auto.
      * right. exists ys. auto.
    + intros [s|[ys [[<-|m] diff]]];[now left;left|left;right;auto|].
      right. exists ys. auto.
Qed.

Theorem optimum h k P n : 0 < h -> goal h k P ->
  ((exists t:machine n, detects h k P t) <-> charge h k <= n).
Proof.
  intros pos choice. split;[intros [t ok];exact (@necessary h k P n t pos choice ok)|].
  intro le. destruct (@batch h k (labels h k) (incl_refl _)) as [qs [size tests]].
  rewrite WindowExactCount.count in size.
  assert (len : length (qs ++ repeat [] (n-charge h k)) = n)
    by (rewrite length_app,repeat_length;lia).
  rewrite <-len. exists (inspect _ (base h k) false).
  destruct (@classify h k P pos choice) as [no yes].
  intros u [->|[w [i [m ->]]]];rewrite observed.
  - split;[intros [bad|[xs [_ diff]]];[discriminate|congruence]|tauto].
  - split;[intros _;now apply yes|].
    destruct (tests w i m) as [xs [a b]]. intros _. right. exists xs.
    split;[apply in_app_iff;now left|assumption].
Qed.

Print Assumptions scoped.
Print Assumptions classify.
Print Assumptions necessary.
Print Assumptions hidden.
Print Assumptions both.
Print Assumptions batch.
Print Assumptions fixed_batch.
Print Assumptions observed.
Print Assumptions optimum.
