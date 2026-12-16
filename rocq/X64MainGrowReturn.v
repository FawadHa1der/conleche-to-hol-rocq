(** Require only a relation between the old and new prefix bytes,
    not a second copy of the expected file contents. Allocate-in-place
    is allowed. On NULL the failed service may preserve the old block. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps
  X64OutputReturn X64MainArgvReturn X64MainDec32 X64MainOpenReturn X64MainMapDecode
  X64MainCloseDecode X64MainClose X64MainReadRequest X64MainReadNop X64MainReadBytes
  X64MainGrowCode X64MainGrowCall X64MainGrowBranch AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps
  X64OutputReturn X64MainArgvReturn X64MainDec32 X64MainOpenReturn X64MainMapDecode
  X64MainCloseDecode X64MainClose X64MainReadRequest X64MainReadNop X64MainReadBytes
  X64MainGrowCode X64MainGrowCall X64MainGrowBranch AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainGrowReturn.

Definition GrowFrame b sp req stop p :=
  RetFrame b req stop p /\
  regs stop R14 = regs req R14 /\ regs stop R12 = regs req R12 /\
  regs stop RBP = regs req RBP /\
  load 8 (dmem stop) (address (sp+40)) = load 8 (dmem req) (address (sp+40)).
Definition Moved cap req stop :=
  forall i, Z.of_nat i < U cap ->
    dmem stop (offset (regs stop RAX) i) = dmem req (offset (regs req RDI) i).
Definition Success sp cap req stop :=
  regs stop RAX <> W 0 /\ Below sp (regs stop RAX) (add cap cap) /\ Moved cap req stop.

Local Opaque W U load store readExecute closeExecute mapExecute.

Lemma moved_bytes f b sp jobs desc cap ptr xs req stop :
  Reallocation f b sp jobs desc cap ptr xs req -> Moved cap req stop ->
  BytesAt (dmem stop) (regs stop RAX) xs.
Proof.
  intros (Old & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & Before) Copy i x At.
  assert (Bound : (i < List.length xs)%nat) by (apply nth_error_Some; rewrite At; discriminate).
  unfold amount in Size. rewrite Copy by lia. rewrite Old. exact (Before _ _ At).
Qed.

Theorem realloc_return f b sp jobs desc cap ptr xs req stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  GrowFile f -> Reallocation f b sp jobs desc cap ptr xs req ->
  GrowFrame b sp req stop p ->
  (regs stop RAX = W 0 ->
    exists out, drive readExecute 6 (State stop p) bits =
      Some (State out (site b 1499633),skip bits) /\
      regs out R15 = W 0 /\ dmem out = dmem stop /\
      (PrefixFrame ptr xs (dmem req) (dmem stop) -> BytesAt (dmem out) ptr xs)) /\
  (Success sp cap req stop -> 0 < U cap ->
    exists out, drive readExecute 10 (State stop p) bits =
      Some (State out (site b 2633392),skip bits) /\
      PrefixRead f b sp jobs desc (add cap cap) (regs stop RAX) xs out /\
      regs out RSI = offset (regs stop RAX) (List.length xs) /\
      U (regs out RDX) = U cap /\
      dmem out = store 8 (dmem stop) (address sp) (U (site b 1498609))).
Proof.
  intros Low Above Top [[_ [_ Read]] Code] Request (Frame & KeepLen & KeepDouble & KeepFD & KeepJobs).
  pose proof Request as Args.
  destruct Args as (_ & Double & Exact & Len & Twice & FD & Pos & Return & Jobs & Image & Size & Old).
  rewrite Double in Exact.
  destruct (popped f b req stop p (site b 1498655) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  set (d := retData stop). set (a := resumed d bits).
  destruct (result_run b d bits (grow_loaded _ _ _ Loaded Code)) as [Bad Good].
  pose proof (lift_close _ _ _ _ (lift_map _ _ _ _ (lift_argv _ _ _ _ (lift_test _ _ _ _ Ret)))) as Start.
  split.
  - intro Null. exists a. split.
    + exact (X64MainMoves.drive_more readExecute 1 5 _ _ _ _ _ _ Start (Bad Null)).
    + split; [exact Null|]. split; [reflexivity|]. intro Same.
      exact (frame_bytes _ _ _ _ Old Same).
  - intros (Nonzero & Space & Copy) Positive.
    pose proof (moved_bytes _ _ _ _ _ _ _ _ _ _ Request Copy) as Bytes.
    assert (Full : cap = used xs) by (unfold used; rewrite Size, W_U; reflexivity).
    assert (Input : InputReady f b sp jobs (used xs) (regs stop RAX) a).
    { split; [exact (eq_trans (eq_trans KeepLen Len) Full)|]. split; [reflexivity|].
      split; [exact (caller_stack d sp (eq_trans Push Pos))|].
      split; [exact (eq_trans KeepJobs Jobs)|]. split; [exact Loaded|].
      change (exists v, load 8 (dmem stop) (callSP (retData stop)) = Some v).
      rewrite Push. exists (U (site b 1498655)). exact Word. }
    destruct (read_request f b sp jobs desc (add cap cap) (used xs) (regs stop RAX) a
      (skip bits) Low Above Top Read Input (eq_trans KeepFD FD) (eq_trans KeepDouble Twice))
      as (out & Call & Next & Write).
    change (dmem a) with (dmem stop) in Write.
    assert (Prefix : PrefixRead f b sp jobs desc (add cap cap) (regs stop RAX) xs out).
    { split; [exact Next|]. rewrite Write.
      exact (store_bytes sp (regs stop RAX) (add cap cap) xs (dmem stop) (site b 1498609)
        ltac:(lia) Space ltac:(lia) Bytes). }
    destruct (request_bounds _ _ _ _ _ _ _ _ _ Prefix ltac:(lia)) as [Dest Count].
    exists out. split.
    + exact (X64MainMoves.drive_more readExecute 5 5 _ _ _ _ _ _
        (X64MainMoves.drive_more readExecute 1 4 _ _ _ _ _ _ Start (Good Nonzero))
        (lift_close _ _ _ _ Call)).
    + split; [exact Prefix|]. split; [exact Dest|]. split; [lia|exact Write].
Qed.

End X64MainGrowReturn.
Print Assumptions X64MainGrowReturn.moved_bytes X64MainGrowReturn.realloc_return.
