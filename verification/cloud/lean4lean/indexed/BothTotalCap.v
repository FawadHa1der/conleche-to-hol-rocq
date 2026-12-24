(** Knowing only an upper bound D on the output origin trades one
    probe for a larger minimum height on small-origin transcripts. *)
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

Definition restricted k D n (t:strategy n) :=
  forall u v, vlevel_wf (S k) u -> vlevel_wf (S k) v -> peaks (S k) v -> val [] v <= D ->
    (result t u v = true <-> collapsed (env k u v)).
Definition capped k D n (t:strategy n) (H:nat -> nat) :=
  forall u v, vlevel_wf (S k) u -> vlevel_wf (S k) v -> peaks (S k) v -> val [] v <= D ->
    within t u v (H (val [] v)).

Fixpoint gather U (f:list nat -> strategy 1) : strategy (U+1) :=
  match U as i return strategy (i+1) with
  | 0 => f []
  | S j => ask_input (ray j 1) (fun x => gather j (fun rs => f (rs ++ [x])))
  end.
Definition short U D := gather U (fun rs =>
  ask_output (map (BothTotal.select D) rs) (fun y => return_bool (D <? y))).

Lemma answers U u v : forall f,
  result (gather U f) u v = result (f (map (unit u) (seq 0 U))) u v.
Proof.
  induction U as [|j ih];intro f;[reflexivity|].
  cbn [gather result]. rewrite ih,seq_S,map_app. reflexivity.
Qed.

Lemma small U u v h : 1 <= h -> forall f,
  (forall rs, within (f rs) u v h) -> within (gather U f) u v h.
Proof.
  intro pos. induction U as [|j ih];intros f ok;[apply ok|].
  split.
  - intro i. rewrite ray_at. destruct (i =? j);lia.
  - apply ih. intro rs. apply ok.
Qed.

Theorem fast k D : restricted k D (short (S k) D).
Proof.
  intros u v wu wv reg bound. unfold short. rewrite answers. cbn [result].
  rewrite map_map,Nat.ltb_lt,(@witness k u v wu wv reg).
  fold (BothTotal.board (S k) u D).
  split.
  - intro gt. destruct (reg (BothTotal.board (S k) u D) ltac:(lia))
      as (i & t & lt & cap & eq & low).
    exists i. split;[assumption|]. split.
    + rewrite at_index in eq by exact lt. unfold BothTotal.select in eq.
      destruct (Nat.eqb_spec (unit u i) 0);lia.
    + apply live_exact. intro ys. specialize (low ys). lia.
  - intros (i & lt & z & l). pose proof (@dominates v i l (BothTotal.board (S k) u D)) as big.
    rewrite at_index in big by exact lt. rewrite z in big. exact big.
Qed.

Theorem small_enough k D H : (forall c, c <= D -> S D <= H c) ->
  capped k D (short (S k) D) H.
Proof.
  intros ge u v wu wv reg cap. specialize (ge _ cap).
  apply small;[lia|]. intro rs. split;[|exact I]. intro i.
  destruct (lt_dec i (length (map (BothTotal.select D) rs))) as [lt|le].
  - pose proof (nth_In _ 0 lt) as m. apply in_map_iff in m as [x [<- _]].
    unfold BothTotal.select. destruct (x =? 0);lia.
  - rewrite nth_overflow by lia. lia.
Qed.

Definition hiding U D := VLMax (strat_numeral D) (full U).

Lemma hiding_spec k D :
  vlevel_wf (S k) (hiding (S k) D) /\ peaks (S k) (hiding (S k) D) /\
  val [] (hiding (S k) D) = D /\ forall i, i < S k -> live (hiding (S k) D) i = true.
Proof.
  destruct (formed (S k)) as [w [dep plainM]].
  assert (a : vlevel_wf (S k) (hiding (S k) D)) by exact (conj (proj1 (constant k D)) w).
  split;[exact a|]. split.
  - apply (@peak _ _ a). unfold hiding. cbn [plain]. apply andb_true_iff. split.
    + induction D;cbn;auto.
    + clear -plainM. unfold full in *. induction (seq 0 (S k));cbn in *;auto.
  - unfold hiding. cbn [vlevel_eval]. split.
    + rewrite strat_numeral_eval. pose proof (at_origin (full (S k))). lia.
    + intros i lt. apply live_exact. intro xs. cbn [vlevel_eval].
      pose proof (@collect_lower (seq 0 (S k)) xs i ltac:(apply in_seq;lia)). unfold full. lia.
Qed.

Lemma forced k D n (t:strategy n) : restricted k D t ->
  exists u, vlevel_wf (S k) u /\
    result t u (hiding (S k) D) = true /\ S k <= spent t u (hiding (S k) D).
Proof.
  intro ok. set (U := S k). set (v := hiding U D).
  destruct (hiding_spec k D) as (w & p & z & star).
  destruct (formed U) as [wf _].
  assert (base : result t (full U) v = false).
  { apply not_true_is_false. unfold v,U. unfold U in wf.
    rewrite (ok _ _ wf w p ltac:(lia)),(@witness k _ _ wf w p).
    intros (i & m & eq & _). unfold unit,full in eq.
    pose proof (@collect_lower (seq 0 (S k)) (ray i 1) i ltac:(apply in_seq;lia)) as ge.
    rewrite ray_at,Nat.eqb_refl in ge. lia. }
  assert (scope : forall i, In i (seq 0 U) -> i < U) by (intros i m;apply in_seq in m;lia).
  assert (alt : forall i, In i (seq 0 U) -> result t (mask U i) v = true).
  { intros i m. destruct (controlled (scope i m)) as [wi _]. unfold v,U. unfold U in wi.
    rewrite (ok _ _ wi w p ltac:(lia)),(@witness k _ _ wi w p). exists i.
    split;[apply scope,m|]. split;[|apply star,scope,m].
    assert (zero : val (ray i 1) (omit U i) = 0).
    { apply omit_zero. intros j _ ne. rewrite ray_at. destruct (Nat.eqb_spec j i);congruence. }
    unfold unit,mask. cbn [vlevel_eval]. unfold U in zero. now rewrite zero. }
  destruct (@late U n t v _ (seq_NoDup U 0) ltac:(discriminate) scope base alt)
    as (i & m & le).
  rewrite length_seq in le. exists (mask U i). exact (conj (proj1 (controlled (scope i m))) (conj (alt i m) le)).
Qed.

Print Assumptions answers.
Print Assumptions small.
Print Assumptions fast.
Print Assumptions small_enough.
Print Assumptions hiding_spec.
Print Assumptions forced.
