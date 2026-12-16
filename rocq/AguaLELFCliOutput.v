(** Carry the actual two-argument stack, observed line and zero return
    to the source CLI outcomes for the one-byte file name. The two
    programs retain their respective output formats. *)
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
  AguaLELFChildSource AguaLELFOutputReport AguaLELFReportCases
  AguaLELFOutputCases AguaLELFGuardCases
  AguaLELFGuardOutput AguaLELFCliCases AguaLELFSourceCli.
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
Module AguaLELFCliOutput.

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
    (U (regs result RAX) = 0 -> AguaLELFCliCases.Cases input pins) /\
    (after = stream ++ acceptBytes ->
      X64Words.S (regs (machine resumed) RAX) = 7 /\
      AguaLELFCliCases.Cases input pins) /\
    ((cap < List.length (lineBytes l))%nat ->
      ~ In 10 (firstn cap (lineBytes l)) /\ X64Words.S (regs (machine resumed) RAX) = -1).

Lemma result value sp input pins target called last final out l stream cap :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLELFGuardOutput.Result value sp input pins target called last final out l stream cap ->
  Result value sp input pins target called last final out l stream cap.
Proof.
  intros Small (after & stop & resumed & m & finalState & tail & Write & Bytes & Ret & Frame &
    Pop & Service & Cost & Run & Mem & Stack & Decision & Exact & Zero & Printed & Short).
  exists after,stop,resumed,m,finalState,tail.
  split; [exact Write|]. split; [exact Bytes|]. split; [exact Ret|]. split; [exact Frame|].
  split; [exact Pop|]. split; [exact Service|]. split; [exact Cost|]. split; [exact Run|].
  split; [exact Mem|]. split; [exact Stack|]. split; [exact Decision|].
  split; [exact Exact|]. split.
  - intro Ok. exact (AguaLELFCliCases.classify _ _ Small (Zero Ok)).
  - split; [|exact Short]. intro Seen. destruct (Printed Seen) as [N Cases].
    exact (conj N (AguaLELFCliCases.classify _ _ Small Cases)).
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
  Z.of_nat (List.length input) < halfModulus ->
  AguaLELFGuardOutput.Observed f value sp input d target bits pins ->
  Observed f value sp input d target bits pins.
Proof.
  intros Small (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l &
          Trace & Jump & Whole & Format & All).
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|]. split; [exact Jump|]. split; [exact Whole|]. split; [exact Format|].
  intros stream cap. exact (result _ _ _ _ _ _ _ _ _ _ _ _ Small (All stream cap)).
Qed.

Theorem original f (value : Z -> word) input d target bits :
  value 2642560 <> value 2642472 ->
  Z.of_nat (List.length input) <= 35184368670344 ->
  (AguaLELFSourceCli.file = [97%nat] /\
   X64MainBootFrame.Name demoStack (dmem (X64MainBootStack.initial demoStack target d))) /\
  Observed (AguaLELFBootImage.executable (octet f)) value demoStack input
    (X64MainBootStack.initial demoStack target d) target bits (filePins f).
Proof.
  intros Distinct Size. split.
  - split; [reflexivity|]. exact (X64MainBootStack.pathname demoStack target (dmem d) demo_wide).
  - apply observe; [unfold halfModulus; lia|].
    exact (AguaLELFGuardOutput.original f value input d target bits Distinct Size).
Qed.
End AguaLELFCliOutput.
Print Assumptions AguaLELFCliOutput.result AguaLELFCliOutput.observe
  AguaLELFCliOutput.original.
