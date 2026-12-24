(** A single Boolean assignment carries unbounded signal whenever
    the public penalty admits escape. No bound on output depth. *)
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

Definition carries d w v := forall t, t <= val (encode d (bits w) t) v.

Lemma fill_at d xs h : val xs (input d) < nth 0 xs 0 ->
  forall i, i < arity d ->
    nth i (map (pulse (val xs (input d)) h) xs) 0 <=
      nth i (encode d (bits (read_word d xs)) (S h)) 0.
Proof.
  intros big [|i] lt.
  - rewrite map_zero by (unfold pulse;reflexivity).
    unfold pulse. cbn [encode nth]. destruct (_ <=? _);lia.
  - pose proof (@fill d xs big (S i) lt) as p.
    rewrite map_zero in p |- * by (unfold pulse;reflexivity).
    unfold pulse in p |- *. pose proof (@only d xs (S i) lt ltac:(lia)) as low.
    rewrite (proj2 (Nat.leb_le _ _) low) in p |- *. exact p.
Qed.

Theorem ray d v : vlevel_wf (arity d) v ->
  (collapsed (world_at d v) <->
    0 < val [1] v /\ exists w, In w (words d) /\ carries d w v).
Proof.
  intro wf. pose proof (installation wf) as ok.
  unfold world_at. rewrite (collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok),(escape_spec ok).
  split.
  - intros [all [n [y [xs [[eq|[]] hit]]]]]. injection eq as <- <-.
    split;[apply (first wf),all|]. exists (read_word d xs).
    split;[apply lengths;unfold read_word;now rewrite length_map,length_seq|].
    intros [|t];[lia|]. eapply Nat.le_trans.
    + exact (proj2 (proj2 (pulsed (val xs (input d)) t xs v)) hit).
    + apply (@ZeroFace.mono _ _ _ _ wf). exact (@fill_at d xs t (@high d xs v wf hit)).
  - intros [start [w [_ go]]]. unfold carries in go. split.
    + intros [|b];[now apply first|].
      exists nameF,v,(encode d (bits w) (S (S b))). split;[now left|].
      split;[pose proof (@cheap d (bits w) (S (S b)) d (le_n _));lia|apply go].
    + exists nameF,v,(encode d (bits w) (S (S (depth v)))). split;[now left|].
      pose proof (@cheap d (bits w) (S (S (depth v))) d (le_n _)).
      specialize (go (S (S (depth v)))). unfold gap. lia.
Qed.

(** Along any fixed tail of a valuation, an increase over signal
    one certifies domination of every signal. The guard of an imax
    is simultaneously positive at all positive signal values. *)
Lemma responsive xs v t s : 0 < t -> 0 < s ->
  let x := val (t::xs) v in
  let y := val (1::xs) v in
  let z := val (s::xs) v in
  (0 < x -> 0 < y /\ 0 < z) /\ (y < x -> s <= z).
Proof.
  intros ht hs. induction v as [|v ih|a ih b jh|a ih b jh|[|i]];
    cbn [vlevel_eval nth] in *;try lia.
  unfold vlevel_imax_nat. destruct (val (t::xs) b),(val (1::xs) b),(val (s::xs) b);lia.
Qed.

Lemma bounded_slots d p : Forall (fun i => i <= 1) (SharedCNF.values d p).
Proof.
  revert p. induction d;intro p;[constructor|]. cbn [SharedCNF.values].
  constructor;[destruct (p 0);cbn;lia|]. constructor;[destruct (p 0);cbn;lia|apply IHd].
Qed.

Lemma unit d w v : vlevel_wf (arity d) v ->
  val (encode d (bits w) 1) v <= val (ones d) v.
Proof.
  intro wf. apply (@ZeroFace.mono _ _ _ _ wf).
  intros i inside. rewrite one_at by assumption.
  destruct i;[exact (le_n 1)|]. cbn [encode nth].
  generalize (bounded_slots d (bits w)). generalize (SharedCNF.values d (bits w)).
  clear inside. revert i. intros i ys small. destruct (lt_dec i (length ys)).
  - exact ((proj1 (Forall_forall _ _) small) _ (@nth_In nat i ys 0 l)).
  - rewrite nth_overflow by lia. lia.
Qed.

Theorem calibrated d v c : vlevel_wf (arity d) v -> val (ones d) v <= c ->
  (collapsed (world_at d v) <->
    0 < val [1] v /\ exists w, In w (words d) /\ c < val (encode d (bits w) (S c)) v).
Proof.
  intros wf bound. rewrite (ray wf).
  split.
  - intros [start [w [m go]]]. split;[assumption|]. exists w. split;[assumption|apply go].
  - intros [start [w [m hi]]]. split;[assumption|]. exists w. split;[assumption|].
    intros [|s];[lia|]. pose proof (@unit d w v wf).
    apply (proj2 (@responsive (SharedCNF.values d (bits w)) v (S c) (S s)
                   ltac:(lia) ltac:(lia))). unfold encode in *. lia.
Qed.

Print Assumptions fill_at.
Print Assumptions ray.
Print Assumptions responsive.
Print Assumptions bounded_slots.
Print Assumptions unit.
Print Assumptions calibrated.
