(** Exact fixed count, with a simultaneous height bound. This includes
    the two degenerate widths where D+2 need not be necessary. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SparseGate WindowCount WinnerHeight FlatList JointFlatList.
From Joint Require MenuLower MenuCount AtlasUpper SignalExact SignalCap FlatPrice
  PeakMachine PeakStatic PeakStaticTwo FlatZero MarkerSplit DeepEdge DeepInside OneExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation cap := SignalCap.cap.
Local Abbreviation amount := MarkerSplit.charge.

Definition cost h k D :=
  if (h=?0) || (D<=?width h k) then FlatPrice.cost h k D
  else if k=?0 then (if h=?1 then 3 else amount h 0+2)
  else if D=?S (width h k) then amount h k+3
  else if k=?1 then amount h 1+h+4
  else MenuCount.price h k.

Lemma pad_list h k D m n H :
  observes h k D m (PeakMachine.total h k) -> m<=n -> cap h k D<=H ->
  fixed h k D n H.
Proof.
  intros (qs & read & len & low & ok) count height.
  exists (qs++repeat [] (n-m)),(fun rs=>read (firstn (length qs) rs)).
  split;[rewrite length_app,repeat_length;lia|]. split.
  - apply Forall_app. split;[exact (WinnerHeight.monotone height low)|].
    generalize (n-m) as p. intro p. induction p;[constructor|].
    constructor;[constructor|assumption].
  - intros u wf dep. unfold PeakStatic.answer. rewrite map_app. replace (length qs) with
      (length (map (fun x=>vlevel_eval x u) qs)) by apply length_map.
    rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r. now apply ok.
Qed.

Lemma short h k D n H : h=0 \/ h=1 /\ k=0 /\ width h k<D ->
  (fixed h k D n H <-> FlatPrice.cost h k D<=n /\ cap h k D<=H).
Proof.
  intro edge. split.
  - intros (qs & f & <- & small & ok). split.
    + exact (@FlatPrice.lower h k D qs f ok).
    + apply (proj1 (SignalExact.optimum h k D H)). now exists qs,f.
  - intros [count height]. refine (pad_list _ count height).
    destruct edge as [->|[-> [-> deep]]].
    + destruct (@JointFlatList.ordinary 0 k D (S k)) as (qs & f & len & low & ok).
      exists qs,f. split;[exact len|]. split;[exact low|]. intros u wf dep.
      rewrite (ok u wf dep). now apply FlatZero.axes_all.
    + unfold FlatPrice.cost,FlatPrice.extra. rewrite (proj2 (Nat.eqb_neq D 0) ltac:(lia)).
      exists [[];[1];[1;4]], (fun xs=>match xs with
        | [x;y;z] => (x=?0) && (y<=?3) && ((y=?0) || (z<?4))
        | _=>false end).
      split;[reflexivity|]. split.
      * replace (cap 1 0 D) with 4 by (unfold cap;cbn;unfold width in deep;lia). repeat constructor.
      * intros u wf dep. rewrite (PeakStaticTwo.three wf). cbn [PeakStatic.answer map].
        rewrite !andb_true_iff,orb_true_iff,!Nat.eqb_eq,Nat.leb_le,Nat.ltb_lt. tauto.
Qed.

Theorem exterior h k D n H : 0<h -> 2<=k -> S (S (width h k))<=D ->
  (fixed h k D n H <-> MenuCount.price h k<=n /\ S (S D)<=H).
Proof.
  intros pos many deep. split.
  - intros (qs & f & <- & small & ok). split.
    + exact (@MenuLower.lower h k D qs f pos ltac:(lia) deep ok).
    + replace (S (S D)) with (cap h k D).
      * apply (proj1 (SignalExact.optimum h k D H)). now exists qs,f.
      * unfold cap. destruct (Nat.eqb_spec h 0),(Nat.eqb_spec (h+k) 1);auto;lia.
  - intros [count height]. apply AtlasUpper.enough;try assumption. now rewrite MenuCount.closed by lia.
Qed.

Theorem optimal h k D n H :
  fixed h k D n H <-> cost h k D<=n /\ cap h k D<=H.
Proof.
  unfold cost. destruct (Nat.eqb_spec h 0) as [->|pos].
  - apply short. auto.
  - destruct (Nat.leb_spec D (width h k)) as [small|deep].
    + now apply JointFlatList.optimal.
    + cbn [orb]. destruct (Nat.eqb_spec k 0) as [->|live].
      * destruct (Nat.eqb_spec h 1) as [->|many].
        -- rewrite short by auto. unfold FlatPrice.cost,FlatPrice.extra.
           rewrite (proj2 (Nat.eqb_neq D 0) ltac:(lia)). reflexivity.
        -- replace (cap h 0 D) with (S (S D)) by
             (unfold cap;destruct (Nat.eqb_spec h 0),(Nat.eqb_spec (h+0) 1);auto;lia).
           apply DeepInside.optimal;lia.
      * replace (cap h k D) with (S (S D)) by
          (unfold cap;destruct (Nat.eqb_spec h 0),(Nat.eqb_spec (h+k) 1);auto;lia).
        destruct (Nat.eqb_spec D (S (width h k))) as [->|next].
        -- apply DeepEdge.optimal;lia.
        -- destruct (Nat.eqb_spec k 1) as [->|many].
           ++ apply OneExact.optimal;lia.
           ++ apply exterior;lia.
Qed.

Print Assumptions pad_list.
Print Assumptions short.
Print Assumptions exterior.
Print Assumptions optimal.
