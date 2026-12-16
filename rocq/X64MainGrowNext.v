(** Growth can produce a capacity above the signed range. Only the
    returned chunk length must fit a positive ssize_t. The count and
    comparison with capacity are full-width, unsigned operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps X64OutputFrame
  X64MainCloseDecode X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadNop
  X64MainReadBack X64MainReadBytes X64MainReadStep X64MainGrowCode X64MainGrowCall
  X64MainGrowReturn AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps X64OutputFrame
  X64MainCloseDecode X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadNop
  X64MainReadBack X64MainReadBytes X64MainReadStep X64MainGrowCode X64MainGrowCall
  X64MainGrowReturn AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainGrowNext.

Local Opaque W U store load readExecute closeExecute.

Lemma short_read f b sp jobs desc cap ptr xs sent ys stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  LoopFile f -> Below sp ptr cap -> amount ys < halfModulus ->
  PrefixRead f b sp jobs desc cap ptr xs sent -> Copied b sp ptr xs ys sent stop p ->
  (0 < List.length ys)%nat -> amount (xs ++ ys) < U cap ->
  exists out, drive readExecute 14 (State stop p) bits =
    Some (State out (site b 2633392),skip (skip bits)) /\
    PrefixRead f b sp jobs desc cap ptr (xs ++ ys) out /\
    regs out RSI = offset ptr (List.length (xs ++ ys)) /\
    U (regs out RDX) = U cap - amount (xs ++ ys) /\
    dmem out = store 8 (dmem stop) (address sp) (U (site b 1498609)).
Proof.
  intros Low Above Top (EndCode & BackCode & ReadCode) Space Small Request Reply Pos Fit.
  destruct (X64MainReadStep.advance f b sp jobs desc cap ptr xs sent ys stop p bits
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


Definition Allocator := state -> state -> Prop.
Definition Grows (grow : Allocator) f b sp jobs desc input :=
  forall xs suffix cap ptr req,
    input = xs ++ suffix -> 2642696+b <= U ptr -> Below sp ptr cap ->
    Reallocation f b sp jobs desc cap ptr xs req ->
    0 < U cap < halfModulus ->
    exists stop p, grow (State req (site b 2633424)) (State stop p) /\
      GrowFrame b sp req stop p /\ Success sp cap req stop /\ 2642696+b <= U (regs stop RAX).

Definition Cursor f b sp jobs desc cap ptr xs sent :=
  PrefixRead f b sp jobs desc cap ptr xs sent /\
  2642696+b <= U ptr /\ Below sp ptr cap /\ amount xs < U cap.

Definition twice (bits : Bits) := skip (skip bits).
Definition triple (bits : Bits) := skip (twice bits).

Inductive Continue (grow : Allocator) (f : file) (b : Z) (sp : nat) (jobs desc cap ptr : word)
    (zs : list byte) (stop : data) (p : word) (bits : Bits) :
    word -> word -> data -> Bits -> Prop :=
| Reuse : forall out,
    amount zs < U cap ->
    drive readExecute 14 (State stop p) bits =
      Some (State out (site b 2633392),twice bits) ->
    dmem out = store 8 (dmem stop) (address sp) (U (site b 1498609)) ->
    Continue grow f b sp jobs desc cap ptr zs stop p bits cap ptr out (twice bits)
| Resize : forall req reply q out,
    amount zs = U cap ->
    drive readExecute 15 (State stop p) bits =
      Some (State req (site b 2633424),triple bits) ->
    Reallocation f b sp jobs desc cap ptr zs req ->
    dmem req = store 8 (dmem stop) (address sp) (U (site b 1498655)) ->
    grow (State req (site b 2633424)) (State reply q) ->
    GrowFrame b sp req reply q -> Success sp cap req reply ->
    drive readExecute 10 (State reply q) (triple bits) =
      Some (State out (site b 2633392),skip (triple bits)) ->
    dmem out = store 8 (dmem reply) (address sp) (U (site b 1498609)) ->
    Continue grow f b sp jobs desc cap ptr zs stop p bits
      (add cap cap) (regs reply RAX) out (skip (triple bits)).

Theorem next_read grow f b sp jobs desc cap ptr input xs sent ys suffix stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  GrowFile f -> Grows grow f b sp jobs desc input ->
  input = (xs ++ ys) ++ suffix -> amount input < halfModulus ->
  Cursor f b sp jobs desc cap ptr xs sent -> Copied b sp ptr xs ys sent stop p ->
  (0 < List.length ys)%nat -> amount ys <= U (regs sent RDX) ->
  exists cap' ptr' out rest,
    Continue grow f b sp jobs desc cap ptr (xs ++ ys) stop p bits cap' ptr' out rest /\
    Cursor f b sp jobs desc cap' ptr' (xs ++ ys) out.
Proof.
  intros Low Above Top File ResizeOK Whole Limit (Request & Base & Space & Fit) Reply Pos Size.
  pose proof (amount_nonneg xs). pose proof (amount_nonneg suffix).
  assert (Short : amount (xs ++ ys) < halfModulus).
  { rewrite Whole, amount_app in Limit. lia. }
  destruct (request_bounds _ _ _ _ _ _ _ _ _ Request Fit) as [_ Bound].
  destruct (Z.lt_ge_cases (amount (xs ++ ys)) (U cap)) as [Room|Full].
  - assert (Small : amount ys < halfModulus) by (rewrite amount_app in Short; lia).
    destruct (short_read f b sp jobs desc cap ptr xs sent ys stop p bits
      Low Above Top (proj1 File) Space Small Request Reply Pos Room)
      as (out & Run & Next & _ & _ & Write).
    exists cap,ptr,out,(twice bits). split.
    + exact (Reuse grow f b sp jobs desc cap ptr (xs ++ ys) stop p bits out Room Run Write).
    + exact (conj Next (conj Base (conj Space Room))).
  - assert (Exact : amount (xs ++ ys) = U cap) by (rewrite amount_app in Full |- *; lia).
    assert (Safe : 0 < U cap < halfModulus) by lia.
    assert (Small : amount ys < halfModulus) by (rewrite amount_app in Short; lia).
    destruct (proj2 (full_return f b sp jobs desc cap ptr xs sent ys stop p bits
      Low Above Top File Space Request Reply Pos Small Exact) (proj2 Safe))
      as (req & Run & Args & Push).
    destruct (ResizeOK (xs ++ ys) suffix cap ptr req Whole Base Space Args Safe)
      as (reply & q & Event & Frame & SuccessOK & NewBase).
    destruct (proj2 (realloc_return f b sp jobs desc cap ptr (xs ++ ys) req reply q (triple bits)
      Low Above Top File Args Frame) SuccessOK (proj1 Safe))
      as (out & Back & Next & _ & _ & Write).
    exists (add cap cap),(regs reply RAX),out,(skip (triple bits)). split.
    + exact (Resize grow f b sp jobs desc cap ptr (xs ++ ys) stop p bits req reply q out
        Exact Run Args Push Event Frame SuccessOK Back Write).
    + split; [exact Next|]. split; [exact NewBase|]. split; [exact (proj1 (proj2 SuccessOK))|].
      rewrite (doubled_exact cap (proj2 Safe)). lia.
Qed.

End X64MainGrowNext.
Print Assumptions X64MainGrowNext.short_read X64MainGrowNext.next_read.
