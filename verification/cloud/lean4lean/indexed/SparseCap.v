(** For a fixed public penalty input, decide total collapse for
    EVERY well-scoped hidden output of successor depth at most one. *)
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

Lemma pair_slot d j : 0 < j -> j < arity d ->
  exists i, i < d /\ (j = S (i+i) \/ j = S (S (i+i))).
Proof.
  unfold arity. induction d as [|d ih];intros lo hi;[lia|].
  destruct (lt_dec j (S (d+d))) as [small|large];[|exists d;lia].
  destruct (ih lo small) as [i inside]. exists i;lia.
Qed.

Lemma only d xs j : j < arity d -> 0 < j -> nth j xs 0 <= val xs (input d).
Proof.
  intros inrange pos'. destruct (@pair_slot d j pos' inrange) as [i [lt addr]].
  pose proof (@slots d i xs lt) as t. cbv zeta in t. unfold pos,neg in t.
  cbn [vlevel_eval] in t. destruct addr as [-> | ->];tauto.
Qed.

Lemma small U xs v h : vlevel_wf U v ->
    (forall j, j < U -> nth j xs 0 <= h) -> val xs v <= h + depth v.
Proof.
  intros wf low. induction v;cbn [vlevel_wf] in wf;cbn [vlevel_eval depth].
  - lia.
  - specialize (IHv wf);lia.
  - destruct wf. specialize (IHv1 H). specialize (IHv2 H0). lia.
  - destruct wf. specialize (IHv1 H). specialize (IHv2 H0).
    unfold vlevel_imax_nat. destruct (val xs v2);lia.
  - specialize (low _ wf). lia.
Qed.

Lemma first d v : vlevel_wf (arity d) v ->
  (crosses (fun _ => input d) [(nameF,v)] 0 <-> 0 < val [1] v).
Proof.
  intro wf. split.
  - intros [n [y [xs [[eq|[]] h]]]]. injection eq as <- <-.
    destruct (leap_clip h) as [shallow hit].
    eapply Nat.lt_le_trans;[exact hit|].
    apply (@ZeroFace.mono (arity d) v _ _ wf).
    intros [|j] lt.
    + rewrite map_zero by reflexivity. unfold clip. cbn [nth]. lia.
    + pose proof (@only d (map (clip 0) xs) (S j) lt ltac:(lia)). lia.
  - intro hit. exists nameF,v,[1]. split;[now left|]. split;[|exact hit].
    clear wf. induction d;[reflexivity|].
    cbn [input vlevel_eval]. rewrite Nat.le_0_r in IHd. rewrite IHd. destruct d;reflexivity.
Qed.

Lemma high d xs v : vlevel_wf (arity d) v -> gap (input d) v xs ->
  val xs (input d) < nth 0 xs 0.
Proof.
  intros wf hit. destruct (Nat.lt_ge_cases (val xs (input d)) (nth 0 xs 0));[assumption|].
  exfalso. apply (Nat.lt_irrefl (val xs v)).
  eapply Nat.le_lt_trans;[|exact hit]. apply (@small (arity d) xs v _ wf).
  intros [|i] lt;[assumption|exact (@only d xs (S i) lt ltac:(lia))].
Qed.

Definition valuation d w := encode d (bits w) 3.

Lemma fill d xs : val xs (input d) < nth 0 xs 0 ->
  forall j, j < arity d ->
    nth j (map (pulse (val xs (input d)) 2) xs) 0 <=
      nth j (valuation d (read_word d xs)) 0.
Proof.
  intros big j lt. rewrite map_zero by (unfold pulse;reflexivity).
  unfold pulse. destruct j as [|j].
  - cbn [valuation encode nth]. destruct (_ <=? _);lia.
  - pose proof (@only d xs (S j) lt ltac:(lia)) as lo.
    rewrite (proj2 (Nat.leb_le _ _) lo).
    destruct (@pair_slot d (S j) ltac:(lia) lt) as [i [inside addr]].
    pose proof (@slots d i xs inside) as forms. cbv zeta in forms.
    destruct (@get d (bits (read_word d xs)) 3 i inside) as [p q].
    assert (bit_at : bits (read_word d xs) i = decode xs i).
    { unfold bits,read_word.
      assert (bound : i < length (map (decode xs) (seq 0 d))) by now rewrite length_map,length_seq.
      rewrite (nth_indep _ _ (decode xs 0) bound),map_nth,seq_nth by assumption. reflexivity. }
    rewrite bit_at in p,q. unfold decode,pos,neg,a in *.
    cbn [vlevel_eval] in p,q,forms. unfold valuation.
    destruct (Nat.ltb_spec 0 (nth (S (i+i)) xs 0));cbn [negb bit] in p,q;
      destruct addr as [addr|addr];rewrite addr;lia.
Qed.

Theorem exact_total d v : vlevel_wf (arity d) v -> depth v <= 1 ->
  (collapsed (world_at d v) <->
     0 < val [1] v /\ exists w, In w (words d) /\ 2 < val (valuation d w) v).
Proof.
  intros wf dep. pose proof (installation wf) as ok. unfold world_at.
  rewrite (collapse_exact ok). unfold totalb. rewrite andb_true_iff,(all_spec ok),(escape_spec ok).
  split.
  - intros [all [n [y [xs [[eq|[]] hit]]]]]. injection eq as <- <-.
    split;[apply (first wf),all|]. exists (read_word d xs).
    split;[apply lengths;unfold read_word;now rewrite length_map,length_seq|].
    destruct (pulsed (val xs (input d)) 2 xs v) as [_ [_ gt]].
    eapply Nat.lt_le_trans;[exact (gt hit)|].
    exact (@ZeroFace.mono _ v _ _ wf (@fill d xs (@high d xs v wf hit))).
  - intros [start [w [inside gt]]]. pose proof (@cheap d (bits w) 3 d (le_n _)) as le.
    fold (valuation d w) in le. split.
    + intros [|b];[now apply first|].
      exists nameF,v,(map (raise b) (valuation d w)). split;[now left|].
      exact (@leap_raise (input d) v 1 (valuation d w) b dep (conj le (Nat.lt_trans _ _ _ (le_n 2) gt))).
    + exists nameF,v,(valuation d w). split;[now left|]. unfold gap. lia.
Qed.

Print Assumptions pair_slot.
Print Assumptions only.
Print Assumptions small.
Print Assumptions first.
Print Assumptions high.
Print Assumptions fill.
Print Assumptions exact_total.
