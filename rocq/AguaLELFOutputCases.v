(** Observe the reported bytes at the modeled output boundary. Use the
    very same returned state and input for the source installation cases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping
  X64MainMoves X64MainReadNop X64MainReadWitness X64MainJointWitness
  X64MainEntryMemory X64MainStreamUpper X64MainBootFrame X64MainBootStack
  X64OutputSteps X64OutputService X64OutputServiceRet X64OutputBytes
  X64OutputReturn X64MainReturnFrame X64PLTDispatch X64OutputFormat X64OutputSink
  AguaLPhysicalLayout AguaLGenLea AguaLSourceOutput AguaLELFWholeImage
  AguaLELFSourceOutput AguaLELFLoadedSource AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit
  AguaLELFBufferedTrace AguaLELFBootImage AguaLELFBootTrace AguaLELFLineBound
  AguaLPendingDriver AguaLELFBootOutput AguaLELFInstallReport
  AguaLELFChildSource AguaLELFOutputReport AguaLELFReportCases.
Import ListNotations X64Words X64 X64ExecutionBound X64ELFMapping
  X64MainMoves X64MainReadNop X64MainReadWitness X64MainJointWitness
  X64MainEntryMemory X64MainStreamUpper X64MainBootFrame X64MainBootStack
  X64OutputSteps X64OutputService X64OutputServiceRet X64OutputBytes
  X64OutputReturn X64MainReturnFrame X64PLTDispatch X64OutputFormat X64OutputSink
  AguaLPhysicalLayout AguaLGenLea AguaLSourceOutput AguaLELFWholeImage
  AguaLELFSourceOutput AguaLELFLoadedSource AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit
  AguaLELFBufferedTrace AguaLELFBootImage AguaLELFBootTrace AguaLELFLineBound.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFOutputCases.

Local Opaque W U readExecute formatted serve demoStack filePins lineBytes statusOf
  AguaLELFBootImage.executable X64MainBootStack.initial.

Definition Result value sp input pins target called last final out l stream cap :=
  exists after stop resumed m result tail,
    serve value cap stream called = Some (after,stop) /\
    after = stream ++ firstn cap (lineBytes l) /\
    OneRet stop resumed /\ Restores 4194304 called resumed /\
    drive readExecute 1 stop last = Some (resumed,last) /\
    X64Words.S (regs (machine resumed) RAX) = reported cap (lineBytes l) /\
    (m <= 4)%nat /\
    drive readExecute (1+m) stop last = Some (State result target,tail) /\
    dmem result = dmem (machine called) /\
    U (regs result RSP) = Z.of_nat sp + 392 /\
    Verdict value input pins final out called l result /\
    (after = stream ++ acceptBytes <-> U (regs result RAX) = 0 /\ (7 <= cap)%nat) /\
    (U (regs result RAX) = 0 -> AguaLELFReportCases.Cases input pins) /\
    (after = stream ++ acceptBytes ->
      X64Words.S (regs (machine resumed) RAX) = 7 /\
      AguaLELFReportCases.Cases input pins) /\
    ((cap < List.length (lineBytes l))%nat ->
      ~ In 10 (firstn cap (lineBytes l)) /\ X64Words.S (regs (machine resumed) RAX) = -1).

Lemma result value sp input pins target called last final out l stream cap :
  AguaLELFOutputReport.Account value sp input pins target called last final out l stream cap ->
  Result value sp input pins target called last final out l stream cap.
Proof.
  intros (after & stop & resumed & m & finalState & tail & Write & Bytes & Ret & Frame &
    Pop & Service & Cost & Run & Mem & Stack & Decision & Exact & _ & Printed & Short).
  pose proof (proj1 (proj1 Decision)) as Status.
  assert (Seen : after = stream ++ acceptBytes <->
                 U (regs finalState RAX) = 0 /\ (7 <= cap)%nat).
  { split.
    - intro Match. destruct (proj1 Exact Match) as [Flag [Done Fit]].
      exact (conj (proj2 Status (conj Flag Done)) Fit).
    - intros [Zero Fit]. destruct (proj1 Status Zero) as [Flag Done].
      exact (proj2 Exact (conj Flag (conj Done Fit))). }
  assert (Cases : U (regs finalState RAX) = 0 -> AguaLELFReportCases.Cases input pins).
  { intro Zero. apply AguaLELFReportCases.cases. apply AguaLELFChildSource.reduce.
    exact (proj1 (proj2 (proj2 (proj2 Decision))) Zero). }
  exists after,stop,resumed,m,finalState,tail.
  split; [exact Write|]. split; [exact Bytes|]. split; [exact Ret|]. split; [exact Frame|].
  split; [exact Pop|]. split; [exact Service|]. split; [exact Cost|]. split; [exact Run|].
  split; [exact Mem|]. split; [exact Stack|]. split; [exact Decision|].
  split; [exact Seen|]. split; [exact Cases|]. split; [|exact Short].
  intro Match. exact (conj (proj1 (Printed Match)) (Cases (proj1 (proj1 Seen Match)))).
Qed.

Definition Observed f value sp input d target bits pins :=
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AguaLELFBootTrace.Path f value sp input d target bits pins
      caller tail entry steps final rest next branch n out last l /\
    drive readExecute (10+steps+(10+5)+n+1) first tail = Some (called,last) /\
    Line (lineBytes l) /\ formatted value called = Some (lineBytes l) /\
    forall stream cap, Result value sp input pins target called last final out l stream cap.

Theorem observe f value sp input d target bits pins :
  AguaLELFOutputReport.Observed f value sp input d target bits pins ->
  Observed f value sp input d target bits pins.
Proof.
  intros (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l &
          Trace & Jump & Whole & Format & All).
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|]. split; [exact Jump|]. split; [exact Whole|]. split; [exact Format|].
  intros stream cap. apply result. exact (All stream cap).
Qed.

Theorem original f (value : Z -> word) input d target bits :
  value 2642560 <> value 2642472 ->
  Z.of_nat (List.length input) <= 35184368670344 ->
  Observed (AguaLELFBootImage.executable (octet f)) value demoStack input
    (X64MainBootStack.initial demoStack target d) target bits (filePins f).
Proof.
  intros Distinct Size. apply observe.
  exact (AguaLELFOutputReport.original f value input d target bits Distinct Size).
Qed.
End AguaLELFOutputCases.
Print Assumptions AguaLELFOutputCases.result AguaLELFOutputCases.observe
  AguaLELFOutputCases.original.
