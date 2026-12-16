(** Connect the bounded byte service and the decoded main return
    to the same prepared source computation. A short write is allowed,
    even when the checker returned success. *)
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
  AguaLPendingDriver AguaLELFBootOutput AguaLELFInstallReport.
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
Module AguaLELFOutputReport.

Local Opaque W U readExecute formatted serve demoStack filePins lineBytes statusOf
  AguaLELFBootImage.executable X64MainBootStack.initial.

(** The quantifiers cover every stream initially present at this call
    and every additional capacity, including zero. *)
Definition Account value sp input pins target called last final out l stream cap :=
  let xs := lineBytes l in
  exists after stop resumed m result tail,
    serve value cap stream called = Some (after,stop) /\
    after = stream ++ firstn cap xs /\
    OneRet stop resumed /\ Restores 4194304 called resumed /\
    drive readExecute 1 stop last = Some (resumed,last) /\
    X64Words.S (regs (machine resumed) RAX) = reported cap xs /\
    (m <= 4)%nat /\
    drive readExecute (1+m) stop last = Some (State result target,tail) /\
    dmem result = dmem (machine called) /\
    U (regs result RSP) = Z.of_nat sp + 392 /\
    Verdict value input pins final out called l result /\
    (after = stream ++ acceptBytes <->
      regs (machine final) RDX <> W 1 /\ AguaLPendingDriver.CompletedPending input pins /\
      (7 <= cap)%nat) /\
    (U (regs result RAX) = 0 -> AguaLELFInstallReport.Agreement input pins) /\
    (after = stream ++ acceptBytes ->
      X64Words.S (regs (machine resumed) RAX) = 7 /\
      AguaLELFInstallReport.Agreement input pins) /\
    ((cap < List.length xs)%nat ->
      ~ In 10 (firstn cap xs) /\ X64Words.S (regs (machine resumed) RAX) = -1).

Lemma account value sp input pins target called last final out l stream cap :
  AguaLELFBootOutput.Delivered value sp input pins target called last final out l stream cap ->
  Account value sp input pins target called last final out l stream cap.
Proof.
  intros (after & stop & resumed & m & result & tail & Write & Bytes & _ & Ret & Frame &
    Pop & Service & Cost & _ & Run & Mem & Stack & _ & Decision & Exact & Enough & Short).
  pose proof (proj1 (proj1 Decision)) as Status.
  pose proof (proj1 (proj2 (proj2 Decision))) as Accept.
  assert (Source : U (regs result RAX) = 0 -> AguaLELFInstallReport.Agreement input pins).
  { intro Zero. apply AguaLELFInstallReport.loaded.
    exact (proj1 (proj2 (proj2 (proj2 Decision))) Zero). }
  exists after,stop,resumed,m,result,tail.
  split; [exact Write|]. split; [exact Bytes|]. split; [exact Ret|]. split; [exact Frame|].
  split; [exact Pop|]. split; [exact Service|]. split; [exact Cost|]. split; [exact Run|].
  split; [exact Mem|]. split; [exact Stack|]. split; [exact Decision|]. split.
  - split.
    + intro Seen. destruct (proj1 Exact Seen) as [Zero Fits].
      exact (conj (proj1 (proj1 Status Zero)) (conj (proj2 (proj1 Status Zero)) Fits)).
    + intros [Normal [Checked Fits]].
      exact (proj2 Exact (conj (proj2 Status (conj Normal Checked)) Fits)).
  - split; [exact Source|]. split; [|exact Short].
    intro Seen. destruct (proj1 Exact Seen) as [Zero Fits].
    split; [|exact (Source Zero)].
    rewrite (proj1 Accept Zero) in Enough.
    exact (proj2 (Enough Fits)).
Qed.

Definition Observed f value sp input d target bits pins :=
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AguaLELFBootTrace.Path f value sp input d target bits pins
      caller tail entry steps final rest next branch n out last l /\
    drive readExecute (10+steps+(10+5)+n+1) first tail = Some (called,last) /\
    Line (lineBytes l) /\ formatted value called = Some (lineBytes l) /\
    forall stream cap, Account value sp input pins target called last final out l stream cap.

Theorem observe f value sp input d target bits pins :
  AguaLELFBootOutput.Printed f value sp input d target bits pins ->
  Observed f value sp input d target bits pins.
Proof.
  intros (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l &
          Trace & Jump & Whole & Format & All).
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|]. split; [exact Jump|]. split; [exact Whole|]. split; [exact Format|].
  intros stream cap. apply account. exact (All stream cap).
Qed.

Theorem original f (value : Z -> word) input d target bits :
  value 2642560 <> value 2642472 ->
  Z.of_nat (List.length input) <= 35184368670344 ->
  Observed (AguaLELFBootImage.executable (octet f)) value demoStack input
    (X64MainBootStack.initial demoStack target d) target bits (filePins f).
Proof.
  intros Distinct Size. apply observe.
  exact (AguaLELFBootOutput.original f value input d target bits Distinct Size).
Qed.
End AguaLELFOutputReport.
Print Assumptions AguaLELFOutputReport.account AguaLELFOutputReport.observe
  AguaLELFOutputReport.original.
