(** One actual positive read return. New bytes are supplied at the
    requested destination, and only the previous prefix must survive.
    The loop performs a further read iff the capacity was not reached. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps X64OutputFrame
  X64MainCloseDecode X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadNop
  X64MainReadBack X64MainReadBytes AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps X64OutputFrame
  X64MainCloseDecode X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadNop
  X64MainReadBack X64MainReadBytes AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadStep.

Definition LoopFile f := EndFile f /\ FileAt f 1494583 backText /\ FileAt f 1494496 readText.
Definition Copied b sp ptr xs ys sent stop p :=
  ReadFrame b sp sent stop p /\ regs stop RAX = used ys /\
  PrefixFrame ptr xs (dmem sent) (dmem stop) /\ BytesAt (dmem stop) (regs sent RSI) ys.

Local Opaque W U closeExecute readExecute load store.

Lemma advance f b sp jobs desc cap ptr xs sent ys stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  EndFile f -> PrefixRead f b sp jobs desc cap ptr xs sent ->
  Copied b sp ptr xs ys sent stop p ->
  (0 < List.length ys)%nat -> amount ys < halfModulus ->
  exists d, drive closeExecute 6 (State stop p) bits =
    Some (State d (site b 1498679),skip (skip bits)) /\
    InputReady f b sp jobs (used (xs ++ ys)) ptr d /\
    regs d R13 = cap /\ regs d RBP = desc /\ dmem d = dmem stop /\
    BytesAt (dmem d) ptr (xs ++ ys).
Proof.
  intros Low Above Top File Request (Frame & Result & Same & DataBytes) Nonzero Bound.
  pose proof (at_reply _ _ _ _ _ _ _ _ _ _ _ Request Same DataBytes) as Bytes.
  destruct (positive_count ys Nonzero Bound) as [Ok Pos].
  rewrite <- Result in Ok, Pos.
  destruct (proj2 (read_return f b sp jobs desc cap (used xs) ptr sent stop p bits
    Low Above Top File (proj1 Request) Frame Ok) Pos)
    as (d & Run & Live & Cap & FD & Mem).
  rewrite Result, used_add in Live.
  exists d. split; [exact Run|]. split; [exact Live|]. split; [exact Cap|].
  split; [exact FD|]. split; [exact Mem|]. rewrite Mem. exact Bytes.
Qed.

Theorem next_request f b sp jobs desc cap ptr xs sent ys stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  LoopFile f -> Below sp ptr cap -> U cap <= halfModulus ->
  PrefixRead f b sp jobs desc cap ptr xs sent -> Copied b sp ptr xs ys sent stop p ->
  (0 < List.length ys)%nat -> amount (xs ++ ys) < U cap ->
  exists out, drive readExecute 14 (State stop p) bits =
    Some (State out (site b 2633392),skip (skip bits)) /\
    PrefixRead f b sp jobs desc cap ptr (xs ++ ys) out /\
    regs out RSI = offset ptr (List.length (xs ++ ys)) /\
    U (regs out RDX) = U cap - amount (xs ++ ys) /\
    dmem out = store 8 (dmem stop) (address sp) (U (site b 1498609)).
Proof.
  intros Low Above Top (EndCode & BackCode & ReadCode) Space Limit Request Reply Pos Fit.
  assert (Small : amount ys < halfModulus)
    by (rewrite amount_app in Fit; pose proof (amount_nonneg xs); lia).
  destruct (advance f b sp jobs desc cap ptr xs sent ys stop p bits
    Low Above Top EndCode Request Reply Pos Small)
    as (d & Ret & Live & Cap & FD & Mem & Bytes).
  pose proof Live as Keep.
  destruct Keep as (Length & _ & _ & _ & Image & _).
  assert (Different : regs d R14 <> regs d R13).
  { rewrite Length, Cap. intro Bad. apply (f_equal U) in Bad.
    pose proof (U_range cap). rewrite used_exact in Bad by lia. lia. }
  set (rest := skip (skip bits)).
  pose proof (proj1 (back_run b d rest (back_loaded _ _ _ Image BackCode)) Different) as Back.
  destruct (read_request f b sp jobs desc cap (used (xs ++ ys)) ptr (checked d) rest
    Low Above Top ReadCode Live FD Cap) as (out & Call & Next & Write).
  change (dmem (checked d)) with (dmem d) in Write.
  assert (Prefix : PrefixRead f b sp jobs desc cap ptr (xs ++ ys) out).
  { split; [exact Next|]. rewrite Write. exact (store_bytes sp ptr cap (xs ++ ys)
      (dmem d) (site b 1498609) ltac:(lia) Space ltac:(lia) Bytes). }
  destruct (request_bounds _ _ _ _ _ _ _ _ _ Prefix Fit) as [Dest Room].
  exists out. split.
  - apply lift_close. exact (X64MainMoves.drive_more closeExecute 9 5 _ _ _ _ _ _
      (X64MainMoves.drive_more closeExecute 6 3 _ _ _ _ _ _ Ret Back) Call).
  - split; [exact Prefix|]. split; [exact Dest|]. split; [exact Room|].
    rewrite Mem in Write. exact Write.
Qed.

Theorem exactly_full f b sp jobs desc cap ptr xs sent ys stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  LoopFile f -> PrefixRead f b sp jobs desc cap ptr xs sent ->
  Copied b sp ptr xs ys sent stop p -> (0 < List.length ys)%nat ->
  amount ys < halfModulus -> amount (xs ++ ys) = U cap ->
  exists out, drive readExecute 10 (State stop p) bits =
    Some (State out (site b 1498635),skip (skip bits)) /\
    regs out R14 = cap /\ regs out R12 = add cap cap /\
    InputReady f b sp jobs cap ptr out /\ regs out R13 = cap /\ regs out RBP = desc /\
    dmem out = dmem stop /\ BytesAt (dmem out) ptr (xs ++ ys).
Proof.
  intros Low Above Top (EndCode & BackCode & _) Request Reply Pos Small Fit.
  destruct (advance f b sp jobs desc cap ptr xs sent ys stop p bits
    Low Above Top EndCode Request Reply Pos Small)
    as (d & Ret & Live & Cap & FD & Mem & Bytes).
  assert (Full : used (xs ++ ys) = cap) by (unfold used; rewrite Fit, W_U; reflexivity).
  rewrite Full in Live. pose proof Live as Keep.
  destruct Keep as (Length & _ & _ & _ & Image & _).
  pose proof (proj2 (back_run b d (skip (skip bits)) (back_loaded _ _ _ Image BackCode))
    (eq_trans Length (eq_sym Cap))) as Back.
  exists (checked d). split.
  - apply lift_close. exact (X64MainMoves.drive_more closeExecute 6 4 _ _ _ _ _ _ Ret Back).
  - split; [exact Length|]. split.
    + change (add (regs d R14) (regs d R14) = add cap cap). rewrite Length. reflexivity.
    + split; [exact Live|]. split; [exact Cap|]. split; [exact FD|]. exact (conj Mem Bytes).
Qed.

Theorem end_request f b sp jobs desc cap ptr xs sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  EndFile f -> Below sp ptr cap -> amount xs < U cap ->
  PrefixRead f b sp jobs desc cap ptr xs sent -> Copied b sp ptr xs [] sent stop p ->
  exists out, drive readExecute 8 (State stop p) bits =
    Some (State out (site b 2633360),skip (skip bits)) /\
    CloseAtCall false f b sp jobs desc (used xs) ptr out /\
    dmem out = store 8 (dmem stop) (address sp) (U (site b 1498697)) /\
    BytesAt (dmem out) ptr xs.
Proof.
  intros Low Above Top File Space Fit [Request Before] (Frame & EOF & Same & _).
  change (regs stop RAX = W 0) in EOF.
  assert (Ok : 0 <= X64Words.S (regs stop RAX)).
  { rewrite EOF. unfold X64Words.S. rewrite U_W. change (0 <= 0). lia. }
  destruct (proj1 (read_return f b sp jobs desc cap (used xs) ptr sent stop p bits
    Low Above Top File Request Frame Ok) EOF) as (out & Run & Close & Write).
  exists out. split; [exact (lift_close _ _ _ _ Run)|]. split; [exact Close|].
  split; [exact Write|]. rewrite Write.
  exact (store_bytes sp ptr cap xs (dmem stop) (site b 1498697) ltac:(lia) Space ltac:(lia)
    (frame_bytes ptr xs _ _ Before Same)).
Qed.

End X64MainReadStep.
Print Assumptions X64MainReadStep.next_request X64MainReadStep.exactly_full
  X64MainReadStep.end_request.
