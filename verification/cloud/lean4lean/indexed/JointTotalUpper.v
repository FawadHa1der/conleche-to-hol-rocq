(** A HiddenBoard.high output axis already reveals the liveness bit. Retain
    these replies from depth-free recognition to test collapse. *)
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
From Joint Require Import BothTotal BothTotalLower BothTotalExact.
From Joint Require Import JointTotal.

Fixpoint fetch c U n (f:list nat -> strategy n) : strategy (U+n) :=
  match U as i return strategy (i+n) with
  | 0 => f []
  | S j => ask_output (ray j (HiddenBoard.high c)) (fun x => @fetch c j n (fun rs => f (rs ++ [x])))
  end.

Lemma fetched c U n u v : forall f:list nat -> strategy n,
  result (fetch c U f) u v = result (f (HiddenBoard.answers c U v)) u v.
Proof.
  induction U as [|j ih];intro f;[reflexivity|].
  cbn [fetch result]. rewrite ih. unfold HiddenBoard.answers at 2. rewrite seq_S,map_app. reflexivity.
Qed.

Lemma limit c U n h u v : HiddenBoard.high c <= h -> forall f:list nat -> strategy n,
  (forall rs, within (f rs) u v h) -> within (fetch c U f) u v h.
Proof.
  intro pos. induction U as [|j ih];intros f ok;[apply ok|].
  split.
  - intro i. rewrite ray_at. destruct (i =? j);lia.
  - apply ih. intro rs. apply ok.
Qed.

Definition compatible U c outs ins :=
  existsb (fun i => (nth i ins 0 =? 0) && (HiddenBoard.high c <=? nth i outs 0)) (seq 0 U).

Lemma axis_value (f:nat -> nat) U i : i < U ->
  nth i (map f (seq 0 U)) 0 = f i.
Proof.
  intro lt. assert (a : i < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  now rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption.
Qed.

Theorem compatible_exact U u v :
  compatible U (val [] v) (HiddenBoard.answers (val [] v) U v)
    (map (unit u) (seq 0 U)) = true <->
  exists i, i < U /\ unit u i = 0 /\ live v i = true.
Proof.
  unfold compatible,HiddenBoard.answers. rewrite existsb_exists.
  split.
  - intros [i [m hit]]. apply in_seq in m.
    rewrite !axis_value in hit by lia. rewrite andb_true_iff,Nat.eqb_eq in hit.
    exists i. rewrite <- active_live. unfold active,high_reply. intuition lia.
  - intros (i & m & z & l). exists i. split;[apply in_seq;lia|].
    rewrite !axis_value by assumption. rewrite z.
    rewrite <- active_live in l. exact l.
Qed.

Definition finish U c outs ins : strategy 2 :=
  ask_output (prepare c c c outs) (fun x =>
    ask_output (prepare c c (S c) outs) (fun y =>
      return_bool (((x <=? c) && (y <=? S c)) && compatible U c outs ins))).

Definition inspect U : strategy (S (U+(U+2))) :=
  ask_output [] (fun c => fetch c U (fun outs => BothTotal.gather U (finish U c outs))).

Theorem upper k : solves k (inspect (S k)).
Proof.
  intros u v wu wv.
  unfold inspect. cbn [result]. rewrite fetched,BothTotal.answers. unfold finish. cbn [result].
  pose proof (@UnaryBlind.correct (S k) v wv) as e. unfold blind in e.
  cbn [run] in e. rewrite inputs in e. unfold UnaryBlind.finish in e. cbn [run] in e.
  rewrite e,andb_true_iff,compatible_exact,(detect wv).
  split;intros [good second];split;try assumption.
  - exact (proj2 (@witness k u v wu wv good) second).
  - exact (proj1 (@witness k u v wu wv good) second).
Qed.

Lemma height k H : (forall c, HiddenBoard.high c <= H c) -> safe k (inspect (S k)) H.
Proof.
  intros cap u v wu wv. specialize (cap (val [] v)).
  split;[intros [|i];cbn;lia|]. apply limit;[exact cap|]. intro outs.
  apply BothTotal.ceiling;[unfold HiddenBoard.high in cap;lia|]. intro ins.
  assert (fits : forall b, b <= S (val [] v) -> forall i,
    nth i (prepare (val [] v) (val [] v) b outs) 0 <= H (val [] v)).
  { intros b le i. destruct (lt_dec i (length (prepare (val [] v) (val [] v) b outs))) as [lt|ge].
    - pose proof (nth_In _ 0 lt) as m.
      pose proof (@prepare_bound (val [] v) (val [] v) b outs le) as p.
      rewrite Forall_forall in p. specialize (p _ m). lia.
    - rewrite nth_overflow by lia. lia. }
  split;[apply fits;lia|]. split;[apply fits;lia|exact I].
Qed.

Print Assumptions fetched.
Print Assumptions limit.
Print Assumptions axis_value.
Print Assumptions compatible_exact.
Print Assumptions upper.
Print Assumptions height.
