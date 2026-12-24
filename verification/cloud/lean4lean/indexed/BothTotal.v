(** The hidden input and output are separate oracles. The promise
    is that the output has an imax-free equivalent. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard BlindRowExact.

Inductive strategy : nat -> Type :=
| return_bool (b:bool) : strategy 0
| ask_input {n} (xs:list nat) (next:nat -> strategy n) : strategy (S n)
| ask_output {n} (xs:list nat) (next:nat -> strategy n) : strategy (S n).

Fixpoint result n (t:strategy n) u v :=
  match t with
  | return_bool b => b
  | ask_input xs f => result (f (val xs u)) u v
  | ask_output xs f => result (f (val xs v)) u v
  end.

Fixpoint within n (t:strategy n) u v h : Prop :=
  match t with
  | return_bool _ => True
  | ask_input xs f => (forall i, nth i xs 0 <= h) /\ within (f (val xs u)) u v h
  | ask_output xs f => (forall i, nth i xs 0 <= h) /\ within (f (val xs v)) u v h
  end.

Definition solves k n (t:strategy n) :=
  forall u v, vlevel_wf (S k) u -> vlevel_wf (S k) v -> peaks (S k) v ->
    (result t u v = true <-> collapsed (env k u v)).

Definition height_ok k n (t:strategy n) (H:nat -> nat) :=
  forall u v, vlevel_wf (S k) u -> vlevel_wf (S k) v -> peaks (S k) v ->
    within t u v (H (val [] v)).

Definition unit u i := val (ray i 1) u.
Definition select c x := if x =? 0 then S c else 0.
Definition board U u c := map (fun i => select c (unit u i)) (seq 0 U).

Lemma at_index U u c i : i < U ->
  nth i (board U u c) 0 = select c (unit u i).
Proof.
  intro lt. unfold board. set (f := fun i => select c (unit u i)).
  assert (a : i < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  now rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption.
Qed.

Theorem witness k u v : vlevel_wf (S k) u -> vlevel_wf (S k) v -> peaks (S k) v ->
  (collapsed (env k u v) <-> exists i, i < S k /\ unit u i = 0 /\ live v i = true).
Proof.
  intros wu wv reg. rewrite <- (@sufficient_total k v wv reg u wu).
  unfold collapse_probe. rewrite visit_run,existsb_exists. unfold digits,unit. split.
  - intros [i [m hit]]. apply in_seq in m. unfold BlindRow.passes in hit.
    rewrite active_live,andb_true_iff,Nat.leb_le in hit. exists i. intuition lia.
  - intros (i & lt & z & l). exists i. split;[apply in_seq;lia|].
    unfold BlindRow.passes. rewrite active_live,z,l. reflexivity.
Qed.

Theorem rises k u v : vlevel_wf (S k) u -> vlevel_wf (S k) v -> peaks (S k) v ->
  (val [] v < val (board (S k) u (val [] v)) v <-> collapsed (env k u v)).
Proof.
  intros wu wv reg. rewrite (@witness k u v wu wv reg). split.
  - intro gt. destruct (reg _ gt) as (i & t & lt & cap & eq & low).
    exists i. split;[assumption|]. split.
    + rewrite at_index in eq by exact lt. unfold select in eq.
      destruct (Nat.eqb_spec (unit u i) 0);lia.
    + apply live_exact. intro ys. specialize (low ys). lia.
  - intros (i & lt & z & l). pose proof (@dominates v i l (board (S k) u (val [] v))) as big.
    rewrite at_index in big by exact lt. rewrite z in big. exact big.
Qed.

Definition conclude rs :=
  ask_output [] (fun c => ask_output (map (select c) rs) (fun y => return_bool (c <? y))).

Fixpoint gather U (f:list nat -> strategy 2) : strategy (U+2) :=
  match U as i return strategy (i+2) with
  | 0 => f []
  | S j => ask_input (ray j 1) (fun x => gather j (fun rs => f (rs ++ [x])))
  end.

Lemma answers U u v : forall f,
  result (gather U f) u v = result (f (map (unit u) (seq 0 U))) u v.
Proof.
  induction U as [|j ih];intro f;[reflexivity|].
  cbn [gather result]. rewrite ih,seq_S,map_app. reflexivity.
Qed.

Lemma ceiling U u v h : 1 <= h -> forall f,
  (forall rs, within (f rs) u v h) -> within (gather U f) u v h.
Proof.
  intro pos. induction U as [|j ih];intros f ok;[apply ok|].
  split.
  - intro i. rewrite ray_at. destruct (i =? j);lia.
  - apply ih. intro rs. apply ok.
Qed.

Theorem upper k : solves k (gather (S k) conclude).
Proof.
  intros u v wu wv reg. rewrite answers. unfold conclude. cbn [result].
  rewrite map_map,Nat.ltb_lt. exact (@rises k u v wu wv reg).
Qed.

Theorem height k H : (forall c, S c <= H c) -> height_ok k (gather (S k) conclude) H.
Proof.
  intros ge u v _ _ _. specialize (ge (val [] v)).
  apply ceiling;[lia|]. intro rs. split;[intros [|i];cbn;lia|].
  split;[|exact I]. intro i. destruct (lt_dec i (length (map (select (val [] v)) rs))) as [lt|le].
  - pose proof (nth_In _ 0 lt) as m. apply in_map_iff in m as [x [<- _]].
    unfold select. destruct (x =? 0);lia.
  - rewrite nth_overflow by lia. lia.
Qed.

Print Assumptions at_index.
Print Assumptions witness.
Print Assumptions rises.
Print Assumptions answers.
Print Assumptions ceiling.
Print Assumptions upper.
Print Assumptions height.
