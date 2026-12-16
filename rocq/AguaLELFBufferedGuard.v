(** Execute the ten main epilogue instructions and five guard instructions
    starting at the checker return. The same register values determine
    the guard and the request. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ELFMapping X64ELFMainCall X64OutputSteps X64OutputFrame
  X64MainMoves X64MainTail X64MainCalleeSaves X64PrintGuard X64PrintGuardMemory X64OutputCalls
  X64Resident X64MainReturnFrame X64MainJointFrame X64MainEntryMemory X64MainStreamUpper
  X64MainBufferedImage X64ExecutionBound X64NumericExecution
  AguaLPhysicalLayout AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker
  AguaLTrampolineExit AguaLPendingDriver AguaLELFBufferedProtected.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ELFMapping X64ELFMainCall X64OutputSteps X64OutputFrame
  X64MainMoves X64MainTail X64MainCalleeSaves X64PrintGuard X64PrintGuardMemory X64OutputCalls
  X64Resident X64MainReturnFrame X64MainJointFrame X64MainEntryMemory X64MainStreamUpper
  X64MainBufferedImage X64ExecutionBound X64NumericExecution
  AguaLPhysicalLayout AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLNumericChecker
  AguaLTrampolineExit AguaLPendingDriver AguaLELFBufferedProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedGuard.

Local Opaque W U numericExecute checkerText allocBase allocSize inputAddr pinPointer.

Definition Branched f b value sp input pins old entry final branch :=
  (pc branch = W (1499863+b) <->
    regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
  pc branch = destination b (regs (machine branch) RDI) (regs (machine branch) RSI) /\
  regs (machine branch) RDI = regs (machine final) RAX /\
  regs (machine branch) RSI = regs (machine final) RDX /\
  regs (machine branch) RSP = address (sp+376) /\
  ImageAt f b (dmem (machine branch)) /\
  X64OutputCalls.Ready (machine branch) /\
  Resident b (origin f b value sp input old) (dmem (machine branch)) /\
  BranchFrame sp (dmem entry) (machine branch).

Theorem buffered_guard f b value sp input pins old rs entry final rest :
  GuardFile f checkerText -> StackRoom b sp -> StackTop sp ->
  Protected f b value sp input pins old rs entry final ->
  exists next branch,
    drive numericExecute 10 final rest = Some (State next (printPC b),rest) /\
    Nonvolatile rs next /\
    drive numericExecute (10+5) final rest = Some (branch,skip (skip rest)) /\
    Branched f b value sp input pins old entry final branch.
Proof.
  intros File (Low & Above & Fit) Top
    (Return & Outcome & PostCall & Saved & FinalImage & Kept & Higher).
  unfold StackTop in Top. assert (EndStack : Z.of_nat (sp+384) < wordModulus) by lia.
  pose proof (@returned_stack _ _ _ _ _ (proj2 (proj1 (proj2 (proj1 Return))))) as Stack.
  assert (Ret : final = State (machine final) (returnPC b)).
  { rewrite <- (proj1 Outcome). destruct final. reflexivity. }
  pose proof (image_saves _ _ _ Saved) as Read.
  pose proof (to_bytes f b _ 1499808 1495712 guard FinalImage (guard_at _ _ File)
    ltac:(intros i I; change (i<19)%nat in I; unfold Offsets; lia)) as Code.
  destruct (restore_tail b sp (machine final) rest rs PostCall Stack Saved)
    as (next & RunTail & Restored & SP & RDIWord & RSIWord & Frame).
  rewrite <- Ret in RunTail.
  rewrite <- Frame in Read, Code, FinalImage, Kept, Higher.
  destruct (print_guard_memory b sp next rest Low Above EndStack SP Read Code)
    as (out & Gate & Arg1 & Arg2 & NewSP & Mem).
  destruct (branch_frame f b sp next out Low Above EndStack SP Read FinalImage Mem NewSP)
    as [BranchImage Writable].
  exists next,(State out (destination b (regs next RDI) (regs next RSI))).
  split; [exact RunTail|]. split; [exact Restored|].
  split; [exact (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ RunTail Gate)|].
  split.
  { cbn [pc]. rewrite selects_accept, RDIWord, RSIWord.
    exact (register_accept _ _ _ _ _ _ _ _ _ _ _ Return). }
  split; [cbn [pc machine]; now rewrite Arg1, Arg2|].
  split; [exact (eq_trans Arg1 RDIWord)|]. split; [exact (eq_trans Arg2 RSIWord)|].
  split; [exact NewSP|]. split; [exact BranchImage|]. split; [exact Writable|].
  split; [exact (resident_push b sp _ next out Low Above EndStack SP Kept Mem)|].
  exact (pushed_frame sp (dmem entry) next out Top SP Higher Mem NewSP).
Qed.

End AguaLELFBufferedGuard.
