(** Preserve the actual mapped-main prefix and register result while
    exposing the source report at the status returned to the caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import
  X64OutputBytes X64OutputReturn X64MainBootFrame X64MainBootStack
  X64MainReturnFrame X64OutputServiceRet AguaLPhysicalLayout AguaLGenLea
  AguaLELFReturnTrace AguaLELFBufferedTrace AguaLELFBootImage AguaLELFBootEntry.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit
  X64MainLoop X64MainReadBytes AguaLELFLoadedSource AguaLELFBufferedOutput
  AguaLELFChildSource AguaLELFSourceReport AguaLELFBootTrace.
Import
  X64OutputBytes X64OutputReturn X64MainBootFrame X64MainBootStack
  X64MainReturnFrame X64OutputServiceRet AguaLPhysicalLayout AguaLGenLea
  AguaLELFReturnTrace AguaLELFBufferedTrace AguaLELFBootImage AguaLELFBootEntry.
Import ListNotations X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit.
Import X64MainLoop X64MainReadBytes AguaLELFLoadedSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBootReport.

Local Opaque W U checkerText filePins sourceLine statusOf readExecute numericExecute
  demoStack AguaLELFBootImage.executable X64MainBootStack.initial.


Definition Concluded value sp input pins target first tail count called final out l stop left :=
  exists resumed m result remaining,
    OneRet stop resumed /\ Restores 4194304 called resumed /\
    (m <= 4)%nat /\
    drive readExecute 1 stop left = Some (resumed,left) /\
    drive readExecute m resumed left = Some (State result target,remaining) /\
    drive readExecute (count+(1+m)) first tail = Some (State result target,remaining) /\
    regs result RSP = AguaLPhysicalLayout.address (sp+392)%nat /\
    U (regs result RSP) = Z.of_nat sp + 392 /\
    dmem result = dmem (machine resumed) /\
    regs result RAX = W (statusOf l) /\
    Verdict value input pins final out called l result /\
    (U (regs result RAX) = 0 -> AguaLELFSourceReport.ReportAgreement input pins).

Lemma conclude value sp input pins target first tail count called final out l stop left :
  Finished value sp input pins target first tail count called final out l stop left ->
  Concluded value sp input pins target first tail count called final out l stop left.
Proof.
  intros (resumed & m & result & remaining & Ret & Frame & Limit & Pop & Back & Run &
    Stack & EndStack & Memory & Status & Answer).
  exists resumed,m,result,remaining.
  split; [exact Ret|]. split; [exact Frame|]. split; [exact Limit|].
  split; [exact Pop|]. split; [exact Back|]. split; [exact Run|].
  split; [exact Stack|]. split; [exact EndStack|]. split; [exact Memory|].
  split; [exact Status|]. split; [exact Answer|].
  intro Zero. apply AguaLELFSourceReport.reduce. apply AguaLELFChildSource.reduce.
  exact (proj1 (proj2 (proj2 (proj2 Answer))) Zero).
Qed.


Theorem from_main f value sp input d target bits :
  Image f -> InitialCode f -> FileRanges f -> Reserve 4194304 sp input ->
  Wide sp -> ArgumentsAt sp target d ->
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AguaLELFBootTrace.Path f value sp input d target bits (filePins f)
      caller tail entry steps final rest next branch n out last l /\
    forall k stop left,
      drive readExecute k called last = Some (stop,left) -> BeforeRet called stop ->
      Concluded value sp input (filePins f) target first tail (10+steps+(10+5)+n+1+k)
        called final out l stop left.
Proof.
  intros File Code Ranges Space Fit Args.
  destruct (AguaLELFBootTrace.from_main f value sp input d target bits File Code Ranges Space Fit Args)
    as (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l & Trace).
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|].
  unfold AguaLELFBootTrace.Path in Trace. cbv zeta in Trace.
  destruct Trace as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & Run).
  intros k stop left Body Pre. apply conclude. exact (Run k stop left Body Pre).
Qed.

Definition Redirected f other sp input d target bits pins :=
  let value := stubs other in
  value 2642560 <> value 2642472 /\
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AguaLELFBootTrace.Path f value sp input d target bits pins caller tail entry steps final rest next branch n out last l /\
    BeforeRet called called /\
    Concluded value sp input pins target first tail (10+steps+(10+5)+n+1)
      called final out l called last.

Theorem redirected f other input d target bits :
  Z.of_nat (List.length input) <= 35184368670344 ->
  Redirected (AguaLELFBootImage.executable (octet f)) other demoStack input
    (X64MainBootStack.initial demoStack target d) target bits (filePins f).
Proof.
  intro Size.
  destruct (AguaLELFBootTrace.redirected f other input d target bits Size)
    as (Distinct & caller & tail & entry & steps & final & rest & next & branch & n & out &
        last & l & Trace & Before & Back).
  split; [exact Distinct|].
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|]. split; [exact Before|].
  apply conclude. exact Back.
Qed.
End AguaLELFBootReport.
Print Assumptions AguaLELFBootReport.conclude AguaLELFBootReport.from_main
  AguaLELFBootReport.redirected.
