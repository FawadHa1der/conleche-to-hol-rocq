(** Finite file overlays. Bounds and disjointness are checked on the
    auxiliary pieces alone. The checker text and pins never enter the
    computation. The original checker slices are installed last. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia
  Structures.Orders Sorting.Permutation Sorting.Mergesort.
From ConLeche Require Import X64Words X64CheckerELFBytes X64ELFMapping X64ELFContent.
Import ListNotations X64Words X64CheckerELFBytes X64ELFMapping X64ELFContent.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ELFSparse.

Definition piece := (Z * list byte)%type.
Definition Present f (x : piece) := FileAt f (fst x) (snd x).
Definition limit (x : piece) := fst x + Z.of_nat (List.length (snd x)).

Module OffsetOrder.
Definition t := piece.
Definition leb (x y : t) := Z.leb (fst x) (fst y).
Infix "<=?" := leb (at level 70, no associativity).
Theorem leb_total : forall x y, leb x y = true \/ leb y x = true.
Proof. intros x y. unfold leb. rewrite !Z.leb_le. lia. Qed.
End OffsetOrder.
Module ByOffset := Mergesort.Sort OffsetOrder.

(** Complement of header, relas, pins, checker text and dynamic.
    All five excluded intervals are half open. *)
Definition room (x : piece) :=
  ((680 <=? fst x) && (limit x <=? 1984)) ||
  ((2824 <=? fst x) && (limit x <=? 12400)) ||
  ((1454308 <=? fst x) && (limit x <=? 1496380)) ||
  ((2629074 <=? fst x) && (limit x <=? 2629568)).

Fixpoint checkFrom cursor (xs : list piece) :=
  match xs with
  | [] => true
  | x :: rest => (cursor <=? fst x) && room x && checkFrom (limit x) rest
  end.
Definition checked xs := checkFrom 0 (ByOffset.sort xs).

Fixpoint overlay (xs : list piece) (other : Z -> byte) : Z -> byte :=
  match xs with
  | [] => other
  | (a,bs) :: rest => putSlice a bs (overlay rest other)
  end.

Definition rebuild xs other text := checkerFileBytes (overlay (ByOffset.sort xs) other) text.

Lemma check_head cursor a bs rest :
  checkFrom cursor ((a,bs)::rest) = true ->
  cursor <= a /\ room (a,bs) = true /\
  checkFrom (a + Z.of_nat (List.length bs)) rest = true.
Proof.
  cbn [checkFrom]. rewrite !andb_true_iff, Z.leb_le. intros [[L R] T].
  exact (conj L (conj R T)).
Qed.

Lemma overlay_hit xs cursor other a bs :
  checkFrom cursor xs = true -> In (a,bs) xs ->
  cursor <= a /\ room (a,bs) = true /\
  forall i v, nth_error bs i = Some v -> overlay xs other (a+Z.of_nat i) = v.
Proof.
  revert cursor. induction xs as [|[b cs] rest IH]; intros cursor OK Here.
  - contradiction.
  - destruct (check_head _ _ _ _ OK) as (Start & Room & Tail).
    destruct Here as [Same|Later].
    + injection Same as E F. subst b cs. split; [exact Start|]. split; [exact Room|].
      intros i v At. cbn [overlay]. exact (put_hit _ _ _ _ _ At).
    + destruct (IH _ Tail Later) as (Bound & Valid & Hit).
      split; [lia|]. split; [exact Valid|]. intros i v At.
      cbn [overlay]. rewrite put_after by lia. exact (Hit _ _ At).
Qed.

Local Opaque dynamic header relas.
Lemma checker_outside text other p :
  Z.of_nat (List.length text) = 1132694 ->
  (680 <= p < 1984 \/ 2824 <= p < 1496380 \/ 2629074 <= p < 2629568) ->
  octet (checkerFileBytes other text) p = other p.
Proof.
  intros Size Place. unfold checkerFileBytes. cbn [octet].
  pose proof header_length. pose proof relas_length.
  rewrite put_before by lia.
  destruct Place as [A|[B|C]].
  - rewrite put_before by lia. rewrite put_before by lia. apply put_after. lia.
  - rewrite put_before by lia. rewrite put_after by lia. apply put_after. lia.
  - rewrite put_after by lia. rewrite put_after by lia. apply put_after. lia.
Qed.

Theorem rebuild_correct xs other text :
  checked xs = true -> Z.of_nat (List.length text) = 1132694 ->
  Forall (Present (rebuild xs other text)) xs.
Proof.
  intros OK Size. apply Forall_forall. intros [a bs] Here.
  assert (Member : In (a,bs) (ByOffset.sort xs)).
  { eapply Permutation_in; [apply ByOffset.Permuted_sort|exact Here]. }
  destruct (overlay_hit (ByOffset.sort xs) 0 other a bs OK Member) as (Lo & Free & Read).
  unfold room,limit in Free. cbn [fst snd] in Free.
  rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le in Free.
  unfold Present,FileAt,rebuild. cbn [fst snd].
  split; [exact Lo|]. split.
  - change (a + Z.of_nat (List.length bs) <= 2711704). lia.
  - intros i v At. assert (Bound : (i < List.length bs)%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite (checker_outside _ _ _ Size) by lia. exact (Read i v At).
Qed.

Lemma overlay_pins xs cursor other p :
  checkFrom cursor xs = true -> 12400 <= p < 1454308 ->
  overlay xs other p = other p.
Proof.
  revert cursor. induction xs as [|[a bs] rest IH]; intros cursor OK Range; [reflexivity|].
  destruct (check_head _ _ _ _ OK) as (_ & Free & Tail).
  unfold room,limit in Free. cbn [fst snd] in Free.
  rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le in Free.
  cbn [overlay]. destruct (Z.lt_ge_cases p a).
  - rewrite put_before by lia. exact (IH _ Tail Range).
  - rewrite put_after by lia. exact (IH _ Tail Range).
Qed.

Theorem rebuild_pins xs other text p :
  checked xs = true -> Z.of_nat (List.length text) = 1132694 ->
  12400 <= p < 1454308 -> octet (rebuild xs other text) p = other p.
Proof.
  intros OK Size Range. unfold rebuild. rewrite (checker_outside _ _ _ Size) by lia.
  exact (overlay_pins (ByOffset.sort xs) 0 other p OK Range).
Qed.

Lemma overlay_same xs f p :
  Forall (Present f) xs -> overlay xs (octet f) p = octet f p.
Proof.
  induction xs as [|[a bs] rest IH]; intro Good; [reflexivity|].
  apply Forall_cons_iff in Good as [Head Tail]. cbn [overlay].
  exact (unchanged f a bs (overlay rest (octet f)) p Head (IH Tail)).
Qed.

Theorem rebuild_same xs f text p :
  CheckerFile f text -> Forall (Present f) xs ->
  octet (rebuild xs (octet f) text) p = octet f p.
Proof.
  intros [_ H D R Code] Good. unfold rebuild,checkerFileBytes. cbn [octet].
  apply unchanged; [exact D|]. apply unchanged; [exact Code|].
  apply unchanged; [exact R|]. apply unchanged; [exact H|].
  apply overlay_same. apply Forall_forall. intros q InSorted.
  apply Forall_forall with (x:=q) in Good; [exact Good|].
  eapply Permutation_in; [apply Permutation_sym, ByOffset.Permuted_sort|exact InSorted].
Qed.

End X64ELFSparse.
Print Assumptions X64ELFSparse.rebuild_correct X64ELFSparse.rebuild_pins X64ELFSparse.rebuild_same.
