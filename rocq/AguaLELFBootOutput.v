(** Execute an explicit output service between the PLT dispatch and
    the decoded RET. Every capacity uses the very same prefix and
    checker result. The service reports failure on short writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping
  X64MainMoves X64MainReadNop X64MainReadWitness X64MainJointWitness
  X64MainEntryMemory X64MainStreamUpper X64MainBootFrame X64MainBootStack
  X64OutputSteps X64OutputService X64OutputServiceRet X64OutputBytes
  X64OutputReturn X64MainReturnFrame X64PLTDispatch X64OutputFormat X64OutputSink
  AguaLPhysicalLayout AguaLGenLea AguaLSourceOutput AguaLELFWholeImage
  AguaLELFSourceOutput AguaLELFLoadedSource AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit
  AguaLELFBufferedTrace AguaLELFBootImage AguaLELFBootTrace AguaLELFLineBound.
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
Module AguaLELFBootOutput.

Local Opaque W U readExecute formatted serve demoStack filePins lineBytes statusOf
  AguaLELFBootImage.executable X64MainBootStack.initial.

Lemma complete_iff (stream : list Z) cap xs :
  Line xs ->
  (stream ++ firstn cap xs = stream ++ acceptBytes <->
   xs = acceptBytes /\ (7 <= cap)%nat).
Proof.
  intro Whole. rewrite app_inv_head_iff.
  destruct (Nat.le_gt_cases (List.length xs) cap) as [Room|Cut].
  - rewrite firstn_all2 by exact Room. split.
    + intro Eq. rewrite Eq in Room. exact (conj Eq Room).
    + intros [Eq _]. exact Eq.
  - split.
    + intro Eq. exfalso. apply (incomplete _ _ Whole Cut).
      rewrite Eq. unfold acceptBytes. do 6 right. left. reflexivity.
    + intros [Eq Enough]. rewrite Eq in Cut. change (cap < 7)%nat in Cut. lia.
Qed.

(** Post-service state is chosen by the transducer. Its RAX is visible
    after RET and before the caller replaces it with main's status. *)
Definition Delivered value sp input pins target called last final out l stream cap :=
  let xs := lineBytes l in
  exists after stop resumed m result tail,
    serve value cap stream called = Some (after,stop) /\
    after = stream ++ firstn cap xs /\
    X64Words.S (regs (machine stop) RAX) = reported cap xs /\
    OneRet stop resumed /\ Restores 4194304 called resumed /\
    drive readExecute 1 stop last = Some (resumed,last) /\
    X64Words.S (regs (machine resumed) RAX) = reported cap xs /\
    (m <= 4)%nat /\
    drive readExecute m resumed last = Some (State result target,tail) /\
    drive readExecute (1+m) stop last = Some (State result target,tail) /\
    dmem result = dmem (machine called) /\
    U (regs result RSP) = Z.of_nat sp + 392 /\
    regs result RAX = W (statusOf l) /\
    Verdict value input pins final out called l result /\
    (after = stream ++ acceptBytes <->
       U (regs result RAX) = 0 /\ (7 <= cap)%nat) /\
    ((List.length xs <= cap)%nat ->
       after = stream ++ xs /\
       X64Words.S (regs (machine resumed) RAX) = Z.of_nat (List.length xs)) /\
    ((cap < List.length xs)%nat ->
       ~ In 10 (firstn cap xs) /\ X64Words.S (regs (machine resumed) RAX) = -1).

Theorem delivered f (value : Z -> word) sp input pins target entry final branch out l old last :
  value 2642560 <> value 2642472 ->
  FileAt f 1495782 returnAccept -> StackTop sp ->
  Branched f 4194304 value sp input pins old entry final branch ->
  Request f value sp entry input pins final branch out l ->
  (AcceptRequest out -> AguaLELFLoadedSource.Agreement input pins) ->
  let called := dispatched value (machine branch) out in
  Exit input pins final branch called target l ->
  Line (lineBytes l) /\
  formatted value called = Some (lineBytes l) /\
  forall stream cap, Delivered value sp input pins target called last final out l stream cap.
Proof.
  intros Distinct File Top Select Asked Agree called Finish.
  pose proof Asked as (Observe & RequestedAt & Saved & Inv & Loaded & _).
  assert (Whole : Line (lineBytes l)).
  { exact (AguaLELFLineBound.complete _ _ _ _ (proj1 (proj2 (proj1 Observe)))
      (proj1 RequestedAt)). }
  pose proof (length_ok _ Whole) as Bound.
  split; [exact Whole|]. split; [exact (exact_bytes _ _ _ Distinct Inv Bound)|].
  intros stream cap.
  destruct (X64OutputSink.execute value called cap stream (lineBytes l) Distinct
    (fresh_ret _ _ _ File Loaded) Inv Bound) as [Write Before].
  set (stop := stopAt called cap (lineBytes l)).
  destruct (proj2 Finish stop Before) as (resumed & Ret & Frame & Run).
  destruct (Run last) as (m & result & tail & Cost & Pop & Back & Full &
    Status & Stack & Mem & Code).
  pose proof (X64OutputSink.popped _ _ _ _ Saved Before Ret) as DataAt.
  pose proof (as_signed cap _ Bound) as Result.
  assert (Reported : X64Words.S (regs (machine resumed) RAX) = reported cap (lineBytes l)).
  { rewrite DataAt. exact Result. }
  pose proof (AguaLELFBufferedTrace.verdict _ _ _ _ _ _ _ _ _ _ _ Asked Agree Code) as Decision.
  assert (SP : U (regs result RSP) = Z.of_nat sp + 392).
  { destruct Select as (_ & _ & _ & _ & Address & _).
    assert (FinalSP : regs result RSP = AguaLPhysicalLayout.address (sp+392)%nat).
    { rewrite Stack, Address. unfold AguaLPhysicalLayout.address.
      rewrite !AguaLGenLea.W_add_W. apply (f_equal W). lia. }
    rewrite FinalSP, (@AguaLPhysicalLayout.address_value (sp+392)%nat Top), Nat2Z.inj_add.
    reflexivity. }
  exists (stream ++ firstn cap (lineBytes l)),stop,resumed,m,result,tail.
  split; [exact Write|]. split; [reflexivity|]. split; [exact Result|].
  split; [exact Ret|]. split; [exact Frame|]. split; [exact Pop|]. split; [exact Reported|].
  split; [exact Cost|]. split; [exact Back|]. split; [exact Full|].
  split; [rewrite Mem,DataAt; reflexivity|]. split; [exact SP|].
  split; [exact Status|]. split; [exact Decision|]. split.
  - rewrite (complete_iff stream cap _ Whole).
    pose proof (proj1 (proj2 (proj2 Decision))) as Zero. now rewrite Zero.
  - split.
    + intro Fits. rewrite firstn_all2 by exact Fits. split; [reflexivity|].
      rewrite Reported. exact (complete_count _ _ Fits).
    + intro Short. split; [exact (incomplete _ _ Whole Short)|].
      rewrite Reported. exact (short_count _ _ Short).
Qed.

Definition Printed f value sp input d target bits pins :=
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AguaLELFBootTrace.Path f value sp input d target bits pins
      caller tail entry steps final rest next branch n out last l /\
    drive readExecute (10+steps+(10+5)+n+1) first tail = Some (called,last) /\
    Line (lineBytes l) /\ formatted value called = Some (lineBytes l) /\
    forall stream cap, Delivered value sp input pins target called last final out l stream cap.

Theorem from_main f (value : Z -> word) sp input d target bits :
  value 2642560 <> value 2642472 ->
  Image f -> InitialCode f -> FileRanges f -> Reserve 4194304 sp input ->
  Wide sp -> ArgumentsAt sp target d ->
  Printed f value sp input d target bits (filePins f).
Proof.
  intros Distinct File Code Ranges Room Fit Args.
  destruct (AguaLELFBootTrace.from_main f value sp input d target bits
    File Code Ranges Room Fit Args)
    as (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l & Trace).
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|]. unfold AguaLELFBootTrace.Path in Trace. cbv zeta in Trace.
  destruct Trace as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Select & _ &
    _ & Jump & Asked & Agree & Finish & _).
  split; [exact Jump|].
  exact (delivered f value sp input (filePins f) target entry final branch out l (dmem d) last
    Distinct (proj2 (proj2 (proj2 Ranges))) (wide_top _ Fit) Select Asked Agree Finish).
Qed.

Theorem original f (value : Z -> word) input d target bits :
  value 2642560 <> value 2642472 ->
  Z.of_nat (List.length input) <= 35184368670344 ->
  Printed (AguaLELFBootImage.executable (octet f)) value demoStack input
    (X64MainBootStack.initial demoStack target d) target bits (filePins f).
Proof.
  intros Distinct Size. rewrite <- (AguaLELFBootImage.pins f).
  destruct (AguaLELFBootImage.image (octet f)) as (File & Code & Ranges & _).
  exact (from_main (AguaLELFBootImage.executable (octet f)) value demoStack input
    (X64MainBootStack.initial demoStack target d) target bits Distinct File Code Ranges
    (proj1 (AguaLELFBufferedTrace.layout input Size)) demo_wide
    (proj1 (X64MainBootStack.arguments demoStack target d demo_wide))).
Qed.

End AguaLELFBootOutput.
Print Assumptions AguaLELFBootOutput.complete_iff AguaLELFBootOutput.delivered
  AguaLELFBootOutput.from_main AguaLELFBootOutput.original.
