(** Keep all actual drive and stack results. For this same execution
    return the source obligations with the anonymous pin and twelve
    slice callers eliminated. This still needs a suitable foreign
    prefix, or a redirected control-flow witness without output. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import
  X64OutputBytes X64OutputLiterals X64OutputReason X64OutputReturn
  X64MainReturnFrame X64OutputServiceRet AguaLPhysicalLayout AguaLGenLea
  AguaLStatementContract AguaLAbortClass AguaLELFReturnTrace AguaLELFBufferedSource.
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
  AguaLELFBufferedTrace AguaLELFConcreteSource.
Import
  X64OutputBytes X64OutputLiterals X64OutputReason X64OutputReturn
  X64MainReturnFrame X64OutputServiceRet AguaLPhysicalLayout AguaLGenLea
  AguaLStatementContract AguaLAbortClass AguaLELFReturnTrace AguaLELFBufferedSource.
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
Import AguaLELFBufferedTrace.
Module AguaLELFConcreteTrace.

Local Opaque W U checkerText filePins jointFile saveCaller sourceLine statusOf
  readExecute numericExecute demoStack rows reason tag.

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
    (U (regs result RAX) = 0 -> AguaLELFConcreteSource.Agreement input pins).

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
  intro Zero. apply AguaLELFConcreteSource.reduce.
  exact (proj1 (proj2 (proj2 (proj2 Answer))) Zero).
Qed.

Definition Execution f value sp mode path desc input d bits rs target pins :=
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AtDispatch f value sp mode path desc input d bits rs target pins
      caller tail entry steps final rest next branch n out last l /\
    forall k stop left,
      drive readExecute k called last = Some (stop,left) -> BeforeRet called stop ->
      Concluded value sp input pins target first tail (10+steps+(10+5)+n+1+k)
        called final out l stop left.

Theorem from_image f value sp mode path desc input d bits rs target :
  Image f -> FileRanges f -> Reserve 4194304 sp input -> StackTop sp -> jobs mode < 2 ->
  CallerWords sp rs target (dmem d) ->
  Execution f value sp mode path desc input d bits rs target (filePins f).
Proof.
  intros File Ranges Room Top Few Saved.
  destruct (AguaLELFBufferedTrace.from_image f value sp mode path desc input d bits rs target
    File Ranges Room Top Few Saved)
    as (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l &
        Trace & Next).
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|]. intros k stop left Body Pre.
  apply conclude. exact (Next k stop left Body Pre).
Qed.

Definition StubExecution f other sp mode path desc input d bits rs target pins :=
  let value := stubs other in
  value 2642560 <> value 2642472 /\
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AtDispatch f value sp mode path desc input d bits rs target pins
      caller tail entry steps final rest next branch n out last l /\
    BeforeRet called called /\
    Concluded value sp input pins target first tail (10+steps+(10+5)+n+1)
      called final out l called last.

Theorem redirected f other path desc input d bits rs target :
  Z.of_nat (List.length input) <= 35184368670344 ->
  StubExecution (jointFile (octet f)) other demoStack (W 0) path desc input
    (saveCaller demoStack rs target d) bits rs target (filePins f).
Proof.
  intro Size.
  destruct (AguaLELFBufferedTrace.redirected f other path desc input d bits rs target Size)
    as (Distinct & caller & tail & entry & steps & final & rest & next & branch & n & out &
        last & l & Trace & Before & EndRun).
  split; [exact Distinct|].
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|]. split; [exact Before|].
  apply conclude. exact EndRun.
Qed.

End AguaLELFConcreteTrace.
Print Assumptions AguaLELFConcreteSource.reduce AguaLELFConcreteSource.completed
  AguaLELFConcreteTrace.conclude AguaLELFConcreteTrace.from_image
  AguaLELFConcreteTrace.redirected.
