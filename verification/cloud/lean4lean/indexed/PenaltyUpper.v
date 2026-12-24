(** The fixed-depth test and the uniform adaptive test. The latter
    spends a single extra question to set the signal amplitude. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF ZeroFace SparseGate
  SparseQueries SparseLast SparseLastCost SparseCap SparseUpper SparseRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import PenaltyRay.

Definition bounded d D n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> depth v <= D ->
    (run t v = true <-> collapsed (world_at d v)).
Definition uniform d n (t:machine n) :=
  forall v, vlevel_wf (arity d) v ->
    (run t v = true <-> collapsed (world_at d v)).
Definition ceiling_on d (H:nat -> nat) n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> forall xs, In xs (transcript t v) ->
    forall i, nth i xs 0 <= H (val (ones d) v).

Fixpoint sweep d c (ws:list word) (start acc:bool) : machine (length ws) :=
  match ws as xs return machine (length xs) with
  | [] => stop (start && acc)
  | w::rest => query (encode d (bits w) (S c))
       (fun y => sweep d c rest start (acc || (c <? y)))
  end.

Lemma sweep_run d c ws v start : forall b,
  run (sweep d c ws start b) v =
    (start && (b || existsb (fun w => c <? val (encode d (bits w) (S c)) v) ws)).
Proof.
  induction ws;intro b;[now destruct b|].
  cbn [sweep run existsb]. rewrite IHws,orb_assoc. reflexivity.
Qed.

Lemma sweep_limit d c ws start : forall b, limited (S c) (sweep d c ws start b).
Proof.
  induction ws;intro b;[exact I|]. split;[|intro r;apply IHws].
  constructor;[reflexivity|]. eapply Forall_impl;[|apply bounded_slots]. cbn. intros;lia.
Qed.

Definition test d c :=
  query [1] (fun x => sweep d c (words d) (0 <? x) false).
Definition calibrate d :=
  query (ones d) (test d).

Lemma test_correct d c v : vlevel_wf (arity d) v -> val (ones d) v <= c ->
  (run (test d c) v = true <-> collapsed (world_at d v)).
Proof.
  intros wf bound. rewrite (@calibrated d v c wf bound).
  cbn [test run]. rewrite sweep_run. cbn [orb].
  rewrite andb_true_iff,Nat.ltb_lt,existsb_exists. setoid_rewrite Nat.ltb_lt. tauto.
Qed.

Lemma test_limit d c : limited (S c) (test d c).
Proof.
  split;[constructor;[lia|constructor]|]. intro x. apply sweep_limit.
Qed.

Theorem known d D : bounded d D (test d (S D)).
Proof.
  intros v wf dep. apply test_correct;[exact wf|].
  pose proof (@small (arity d) (ones d) v 1 wf
    ltac:(intros i h;now rewrite one_at by assumption)). lia.
Qed.

Theorem unknown d : uniform d (calibrate d).
Proof.
  intros v wf. apply test_correct;auto.
Qed.

Theorem actual d : ceiling_on d S (calibrate d).
Proof.
  intros v wf xs [<-|m] i.
  - unfold ones. destruct (lt_dec i (arity d)).
    + change (nth i (ones d) 0 <= S (val (ones d) v)). rewrite one_at by assumption. lia.
    + rewrite nth_overflow by (rewrite repeat_length;lia). lia.
  - exact (asks (test_limit _ _) m i).
Qed.

Definition bare := query [1] (fun r => stop (0 <? r)).

Theorem zero_depth d : bounded d 0 bare.
Proof.
  intros v wf dep. cbn [bare run]. rewrite Nat.ltb_lt,(PenaltyRay.ray wf).
  split;[intro start;split;[exact start|]|tauto].
  exists (repeat true d). split;[apply lengths,repeat_length|]. intros [|t];[lia|].
  pose proof (proj2 (proj2 (pulsed 0 t [1] v)) ltac:(lia)) as hi.
  change (S t <= val [S t] v) in hi.
  eapply Nat.le_trans;[exact hi|]. apply (@ZeroFace.mono _ _ _ _ wf).
  intros [|i] _;[reflexivity|]. destruct i;cbn;lia.
Qed.

Print Assumptions sweep_run.
Print Assumptions sweep_limit.
Print Assumptions test_correct.
Print Assumptions test_limit.
Print Assumptions known.
Print Assumptions unknown.
Print Assumptions actual.
Print Assumptions zero_depth.
