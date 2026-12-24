(** Fixed, nonadaptive probes matching the promise lower bound.
    Query the origin and the escape ray, then both critical batches.
    The answer bits never affect the next query. *)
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

From Joint Require MarkerLower.
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise.

From Joint Require Import OutputWorld.
From Joint Require OutputBudget.

From Joint Require Import OutputDetect.
From Joint Require GuardSignal GuardRay OutputCover.

From Joint Require OutputPaid OutputExact.
From Joint Require Import OutputPromise.

Fixpoint finish n (a:machine n) (enabled:bool) : strategy n :=
  match a with
  | stop answer => return_bool (enabled && answer)
  | query xs next => ask_output xs (fun x => finish (next x) enabled)
  end.

Lemma finished n (a:machine n) enabled u v :
  result (finish a enabled) u v=enabled && run a v.
Proof. induction a;cbn [finish result run];auto. Qed.

Fixpoint scan h k (qs:list (list nat)) (enabled hit:bool)
  : strategy (length qs+length (OutputCover.batch h k)) :=
  match qs with
  | [] => finish (OutputExact.scan (S (width h k)) (OutputCover.batch h k) hit) enabled
  | xs::rest => ask_input xs (fun x =>
    scan h k rest enabled
      (hit || ((x<=?S (width h k)) && (S (width h k)<?val xs (out h k)))))
  end.

Definition trial h k :=
  ask_input [] (fun x => ask_output (ray h k) (fun y =>
    scan h k (GuardCover.batch h k) ((x=?0) && (threshold h k<?y)) false)).

Fixpoint trace n (t:strategy n) u v : list (bool*list nat) :=
  match t with
  | return_bool _ => []
  | ask_input xs next => (true,xs)::trace (next (val xs u)) u v
  | ask_output xs next => (false,xs)::trace (next (val xs v)) u v
  end.

Lemma finish_trace n (a:machine n) enabled u v :
  trace (finish a enabled) u v=map (fun xs => (false,xs)) (transcript a v).
Proof. induction a;cbn [finish trace transcript map];[reflexivity|now rewrite H]. Qed.

Lemma scan_trace h k qs enabled hit u v :
  trace (scan h k qs enabled hit) u v=
    map (fun xs => (true,xs)) qs ++ map (fun xs => (false,xs)) (OutputCover.batch h k).
Proof.
  revert hit. induction qs;intro hit;cbn [scan trace map app].
  - now rewrite finish_trace,OutputExact.fixed.
  - now rewrite IHqs.
Qed.

Theorem fixed h k u v :
  trace (trial h k) u v=(true,[])::(false,ray h k)::
    map (fun xs => (true,xs)) (GuardCover.batch h k) ++
    map (fun xs => (false,xs)) (OutputCover.batch h k).
Proof. unfold trial. cbn [trace]. now rewrite scan_trace. Qed.

Lemma scanned h k qs enabled hit u v :
  2<=h -> vlevel_wf (width h k) v ->
  (result (scan h k qs enabled hit) u v=true <->
    enabled=true /\ (hit=true \/
      (exists xs, In xs qs /\ leap u (out h k) (S (width h k)) xs) \/
      cut h k (base h k) v)).
Proof.
  intros many wf. revert hit. induction qs as [|xs qs ih];intro hit;cbn [scan result In].
  - rewrite finished,andb_true_iff,OutputExact.scanned.
    unfold cut. rewrite (@OutputCover.cover h k v many wf). firstorder.
  - rewrite ih,orb_true_iff,andb_true_iff,Nat.leb_le,Nat.ltb_lt.
    split.
    + intros [on [[done|yes]|[[y [m ok]]|more]]];split;try assumption.
      * now left.
      * right;left. exists xs. now split;[left|].
      * right;left. exists y. now split;[right|].
      * now right;right.
    + intros [on [done|[[y [[<-|m] ok]]|more]]];split;try assumption.
      * now left;left.
      * now left;right.
      * right;left. exists y. auto.
      * now right;right.
Qed.

Lemma scoped_right h k u v : member h k u v -> vlevel_wf (width h k) v.
Proof.
  intros [[_ ->]|(a & z & _ & [wz _] & _ & [->| ->])].
  - apply public_scoped.
  - exact (proj1 (@edited h k z wz)).
  - exact (proj2 (@edited h k z wz)).
Qed.

Theorem correct h k : 2<=h -> OutputPromise.solves h k (trial h k).
Proof.
  intros many u v valid. unfold trial. cbn [result].
  rewrite (@scanned h k _ _ _ u v many (@scoped_right h k u v valid)).
  rewrite (@criterion h k u v ltac:(lia) valid),andb_true_iff,Nat.eqb_eq,Nat.ltb_lt.
  unfold answer,cut. rewrite (GuardCover.sufficient h k u). intuition discriminate.
Qed.

Theorem optimum h k n : 2<=h ->
  ((exists t:strategy n, OutputPromise.solves h k t) <-> OutputPromise.price h k<=n).
Proof.
  intro many. split.
  - intros [t ok]. exact (@OutputPaid.necessary h k n t ltac:(lia) ok).
  - replace (OutputPromise.price h k)
      with (S (S (length (GuardCover.batch h k)+length (OutputCover.batch h k))))
      by (unfold OutputPromise.price;rewrite GuardCover.size,OutputCover.count;lia).
    intro bound. induction bound as [|n le [t ok]].
    + exists (trial h k). now apply correct.
    + exists (ask_input [] (fun _=>t)). exact ok.
Qed.

Print Assumptions fixed.
Print Assumptions scanned.
Print Assumptions correct.
Print Assumptions optimum.
