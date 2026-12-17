(** Every short execution on this very stream ends in the reader
    intervals. This stronger fact handles an arbitrary external target and,
    separately, rules out an early terminal for the 51-name call. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution X64MainMoves
  X64RomNamesBytes X64AlignedPrefix X64StoreNumericSplit X64MatchedSegment
  X64ReaderNumericStep.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution X64MainMoves
  X64RomNamesBytes X64AlignedPrefix X64StoreNumericSplit X64MatchedSegment
  X64ReaderNumericStep.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderNumericCut.
Local Opaque drive numericExecute.

Definition ReaderLeg b k s bits t rest :=
  drive numericExecute k s bits = Some (t,rest) /\
  forall steps final last, drive numericExecute steps s bits = Some (final,last) ->
    ((steps < k)%nat /\ InReader b (pc final)) \/ Remaining k t rest steps final last.

Definition ReaderMove tick k s bits t rest :=
  drive numericExecute k s bits = Some (t,rest) /\
  drive tick k s bits = Some (t,rest).

Lemma reader_take tick b k Q s bits :
  RomNamesFits b -> ReaderPath tick b k Q s ->
  exists t rest, ReaderLeg b k s bits t rest /\
    ReaderMove tick k s bits t rest /\ Q t.
Proof.
  intros Fits Path.
  pose proof (inside_reader tick b k Q s Fits Path) as AlignedHere.
  destruct (aligned_drive tick (InReader b) k Q s AlignedHere bits)
    as (t & rest & Drive & Small & Post).
  exists t,rest. split; [|exact (conj (conj Drive Small) Post)].
  split; [exact Drive|]. intros steps final last Actual.
  destruct (aligned_split tick (InReader b) k Q s AlignedHere steps bits final last Actual)
    as [[Short [Inside _]]|(n & u & more & Count & Before & _ & _ & Later)].
  - left. exact (conj Short Inside).
  - right. rewrite Drive in Before. injection Before as Eq1 Eq2. subst u more.
    exists n. exact (conj Count Later).
Qed.

Lemma reader_append b k n s bits t rest u tail :
  ReaderLeg b k s bits t rest -> ReaderLeg b n t rest u tail ->
  ReaderLeg b (k+n)%nat s bits u tail.
Proof.
  intros [First Before] [Second After]. split.
  - exact (drive_more _ _ _ _ _ _ _ _ _ First Second).
  - intros steps final last Actual.
    destruct (Before steps final last Actual) as [[Short At]|(m & Count & More)].
    + left. split; [lia|exact At].
    + destruct (After m final last More) as [[Short At]|(l & Length & Later)].
      * left. split; [lia|exact At].
      * right. exists l. split; [lia|exact Later].
Qed.

Lemma reader_point b target initial bits steps terminal rest k s mid n t tail :
  pc terminal = target -> Point b target initial bits steps terminal rest k s mid ->
  ReaderLeg b n s mid t tail ->
  Point b target initial bits steps terminal rest (k+n)%nat t tail.
Proof.
  intros PC [Prefix Cut] [Drive Ends]. split.
  - exact (drive_more _ _ _ _ _ _ _ _ _ Prefix Drive).
  - destruct Cut as [[Short InCode]|(m & Count & More)].
    + left. split; [lia|exact InCode].
    + destruct (Ends m terminal rest More) as [[Short InCode]|(l & Length & Later)].
      * left. split; [lia|]. rewrite <- PC. exact (reader_text b _ InCode).
      * right. exists l. split; [lia|exact Later].
Qed.

Lemma reader_remainder b k s bits t tail steps final rest :
  ReaderLeg b k s bits t tail ->
  drive numericExecute steps s bits = Some (final,rest) ->
  ~ InReader b (pc final) -> Remaining k t tail steps final rest.
Proof.
  intros [_ Ends] Drive Outside. destruct (Ends steps final rest Drive)
    as [[_ Inside]|Later]; [contradiction|exact Later].
Qed.
End X64ReaderNumericCut.
