(** One extra question in the full depth-one problem. A signal of
    three both suffices and is necessary for total collapse. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace SparseGate SparseQueries.
From Joint Require Import SparseCap.

Fixpoint collect d (ws:list word) (b:bool) : machine (length ws) :=
  match ws as xs return machine (length xs) with
  | [] => stop b
  | w::rest => query (valuation d w) (fun y => collect d rest (b || (2 <? y)))
  end.

Lemma collect_run d ws v : forall b,
  run (collect d ws b) v = b || existsb (fun w => 2 <? val (valuation d w) v) ws.
Proof.
  induction ws;intro b;[now destruct b|].
  cbn [collect run existsb]. rewrite IHws,orb_assoc. reflexivity.
Qed.

Lemma small_values d : forall p, Forall (fun x => x <= 3) (SharedCNF.values d p).
Proof.
  induction d;intro p;[constructor|]. cbn [SharedCNF.values].
  constructor;[destruct (p 0);cbn;lia|]. constructor;[destruct (p 0);cbn;lia|apply IHd].
Qed.

Lemma collect_cap d ws : forall b, limited 3 (collect d ws b).
Proof.
  induction ws;intro b;[exact I|]. split;[constructor;[lia|apply small_values]|auto].
Qed.

Fixpoint padding n : machine n :=
  match n as k return machine k with
  | 0 => stop false
  | S k => query [] (fun _ => padding k)
  end.
Lemma empty n v : run (padding n) v = false /\ limited 3 (padding n).
Proof.
  induction n as [|n [e h]];[split;auto;exact I|].
  split;[exact e|split;[constructor|auto]].
Qed.

Definition decide d :=
  query [1] (fun x => if 0 <? x then collect d (words d) false else padding (length (words d))).
Definition solves d n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> depth v = 1 ->
    (run t v = true <-> collapsed (world_at d v)).

Lemma upper d v : vlevel_wf (arity d) v -> depth v <= 1 ->
  (run (decide d) v = true <-> collapsed (world_at d v)).
Proof.
  intros wf dep. rewrite (@exact_total d v wf dep).
  cbn [decide run]. destruct (Nat.ltb_spec 0 (val [1] v)).
  - rewrite collect_run. cbn [orb]. rewrite existsb_exists.
    split;[intros [w [m hit]];split;[lia|exists w;split;[exact m|now apply Nat.ltb_lt]]|].
    intros [_ [w [m hit]]]. exists w. split;[exact m|now apply Nat.ltb_lt].
  - rewrite (proj1 (empty _ v)). intuition lia.
Qed.

Lemma safe d : limited 3 (decide d).
Proof.
  split;[constructor;[lia|constructor]|]. intro r. destruct (0 <? r).
  - apply collect_cap.
  - exact (proj2 (empty _ VLZero)).
Qed.

Definition capped d := VLSucc (input d).
Definition veil d := VLMax (capped d) (VLIMax a (pos 0)).

Lemma formed d : 0 < d ->
  vlevel_wf (arity d) (capped d) /\ depth (capped d) = 1 /\
  vlevel_wf (arity d) (veil d) /\ depth (veil d) = 1.
Proof.
  intro pos'. unfold capped,veil. cbn [vlevel_wf depth].
  unfold capped,a,pos. cbn [vlevel_wf depth].
  rewrite (proj2 (proj2 (proj2 (base d)))). pose proof (input_wf d).
  unfold arity in *. repeat split;auto;lia.
Qed.

Lemma blocked d : ~collapsed (world_at d (capped d)).
Proof.
  pose proof (@installation d (capped d) (input_wf d)) as ok.
  unfold world_at. rewrite (collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(escape_spec ok).
  intros [_ [n [v [xs [[eq|[]] gap]]]]]. injection eq as <- <-.
  unfold SharedLevel.gap,capped in gap. cbn [vlevel_eval depth] in gap. lia.
Qed.

Lemma opens d : 0 < d -> collapsed (world_at d (veil d)).
Proof.
  intro lt. destruct (formed lt) as [_ [_ [wf dep]]].
  apply (proj2 (@exact_total d (veil d) wf ltac:(lia))).
  split.
  - unfold veil,capped. cbn [vlevel_eval]. lia.
  - exists (repeat true d). split;[apply lengths,repeat_length|].
    unfold valuation,veil. cbn [vlevel_eval]. destruct d;[lia|].
    apply Nat.lt_le_trans with 3;[lia|]. apply Nat.le_max_r.
Qed.

Lemma hidden d n (t:machine n) : 0 < d -> limited 2 t ->
  run t (veil d) = run t (capped d).
Proof.
  intro pos'. induction t as [b|n xs next ih];[reflexivity|].
  intros [small go]. cbn [run].
  assert (agree : val xs (veil d) = val xs (capped d)).
  { pose proof (@slots d 0 xs pos') as info. cbv zeta in info.
    assert (le : val xs a <= 2) by (destruct xs;[cbn;lia|now inversion small]).
    unfold veil,capped. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val xs (pos 0));lia. }
  rewrite agree. apply ih,go.
Qed.

Theorem required d n h (t:machine n) : 0 < d -> solves d t -> limited h t -> 3 <= h.
Proof.
  intros pos' ok cap. destruct (le_lt_dec 3 h);[assumption|]. exfalso.
  assert (low : limited 2 t).
  { clear ok. induction t as [b|n xs next ih];[exact I|].
    split;[|intro r;apply ih,cap]. eapply Forall_impl;[|exact (proj1 cap)]. cbn. intros;lia. }
  destruct (formed pos') as [w [z [y e]]]. apply (blocked (d:=d)).
  apply (proj1 (ok _ w z)). rewrite <- (hidden pos' low).
  exact (proj2 (ok _ y e) (opens pos')).
Qed.

Print Assumptions collect_run.
Print Assumptions small_values.
Print Assumptions collect_cap.
Print Assumptions empty.
Print Assumptions upper.
Print Assumptions safe.
Print Assumptions formed.
Print Assumptions blocked.
Print Assumptions opens.
Print Assumptions hidden.
Print Assumptions required.
