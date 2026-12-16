(** At a full buffer the CALL overwrites the same eight-byte stack
    slot. All earlier input bytes are below it, hence still available
    for an in-place or moving realloc. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputSteps X64OutputFrame X64OutputDispatch X64MainOpenReturn X64MainMapRoute
  X64MainClose X64MainReadNop X64MainReadBytes X64MainReadStep X64MainGrowCode
  AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputSteps X64OutputFrame X64OutputDispatch X64MainOpenReturn X64MainMapRoute
  X64MainClose X64MainReadNop X64MainReadBytes X64MainReadStep X64MainGrowCode
  AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainGrowCall.

Definition GrowFile f := LoopFile f /\ FileAt f 1494539 growText.
Definition Reallocation f b sp jobs desc cap ptr xs req :=
  regs req RDI = ptr /\ regs req RSI = add cap cap /\
  U (regs req RSI) = U cap + U cap /\
  regs req R14 = cap /\ regs req R12 = add cap cap /\ regs req RBP = desc /\
  regs req RSP = address sp /\
  load 8 (dmem req) (regs req RSP) = Some (U (site b 1498655)) /\
  load 8 (dmem req) (address (sp+40)) = Some (U jobs) /\ ImageAt f b (dmem req) /\
  amount xs = U cap /\ BytesAt (dmem req) ptr xs.

Local Opaque W U store load readExecute.

(** Express the CALL's effect on an arbitrary pre-call state before
    specializing to the result of the preceding TEST. *)
Lemma grow_store b sp a :
  callSP a = address sp ->
  dmem (growCall b a) = store 8 (dmem a) (address sp) (U (site b 1498655)).
Proof.
  intro SP. exact (f_equal (fun q => store 8 (dmem a) q (U (site b 1498655))) SP).
Qed.

Theorem full_return f b sp jobs desc cap ptr xs sent ys stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  GrowFile f -> Below sp ptr cap -> PrefixRead f b sp jobs desc cap ptr xs sent ->
  Copied b sp ptr xs ys sent stop p -> (0 < List.length ys)%nat ->
  amount ys < halfModulus -> amount (xs ++ ys) = U cap ->
  let rest := skip (skip (skip bits)) in
  (halfModulus <= U cap ->
    exists out, drive readExecute 12 (State stop p) bits =
      Some (State out (site b 1499656),rest) /\
      dmem out = dmem stop /\ BytesAt (dmem out) ptr (xs ++ ys)) /\
  (U cap < halfModulus ->
    exists req, drive readExecute 15 (State stop p) bits =
      Some (State req (site b 2633424),rest) /\
      Reallocation f b sp jobs desc cap ptr (xs ++ ys) req /\
      dmem req = store 8 (dmem stop) (address sp) (U (site b 1498655))).
Proof.
  intros Low Above Top [Loop Code] Space Request Reply Nonempty Small Fit rest.
  destruct (exactly_full f b sp jobs desc cap ptr xs sent ys stop p bits
    Low Above Top Loop Request Reply Nonempty Small Fit)
    as (d & Ret & Len & Twice & Input & _ & FD & Mem & Bytes).
  destruct Input as (_ & Ptr & Stack & Jobs & Image & Free).
  pose proof (grow_loaded _ _ _ Image Code) as Loaded.
  pose proof (check_run b d (skip (skip bits)) Loaded) as Check.
  rewrite Len in Check. set (a := tested d R14 (skip (skip bits))).
  pose proof (X64MainMoves.drive_more readExecute 10 2 _ _ _ _ _ _ Ret Check) as Guard.
  split.
  - intro Overflow. rewrite (proj2 (Z.ltb_ge _ _) Overflow) in Guard.
    exists a. split; [exact Guard|]. exact (conj Mem Bytes).
  - intro Safe. rewrite (proj2 (Z.ltb_lt _ _) Safe) in Guard.
    pose proof (stack_slot sp d Stack) as SP.
    assert (Write : dmem (growCall b a) =
      store 8 (dmem d) (address sp) (U (site b 1498655))) by exact (grow_store b sp a SP).
    exists (growCall b a). split.
    + exact (X64MainMoves.drive_more readExecute 12 3 _ _ _ _ _ _ Guard
        (send_run b a rest Loaded Free)).
    + split; [|rewrite Write, Mem; reflexivity].
      split; [exact Ptr|]. split; [exact Twice|]. split.
      * change (U (regs d R12) = U cap + U cap).
        rewrite Twice. exact (doubled_exact cap Safe).
      * split; [exact Len|]. split; [exact Twice|]. split; [exact FD|]. split; [exact SP|].
        split; [exact (@call_return_word (growArgs a) (site b 1498655))|].
        split.
        -- rewrite Write, store_preserves_disjoint_word by exact (apart sp Top). exact Jobs.
        -- split.
           ++ rewrite Write. apply keep_store; [exact Low|exact Above|lia|exact Image].
           ++ split; [exact Fit|]. rewrite Write.
              exact (store_bytes sp ptr cap (xs ++ ys) (dmem d) (site b 1498655)
                ltac:(lia) Space ltac:(lia) Bytes).
Qed.

End X64MainGrowCall.
Print Assumptions X64MainGrowCall.full_return.
