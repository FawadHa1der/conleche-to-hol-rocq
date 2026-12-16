(** Start at main and keep the same mapped image, physical memory and
    residual choice stream at each service transition. The startup
    replies select the no-option, open-success and first-fstat-error
    path. The output continuation accepts actual drive segments through
    the foreign RET boundary. Redirected RETs only witness control flow. *)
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
  X64MainLoop X64MainReadBytes AguaLELFLoadedSource AguaLELFBufferedOutput.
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
Module AguaLELFBootTrace.

Local Opaque W U checkerText filePins sourceLine statusOf readExecute numericExecute
  demoStack AguaLELFBootImage.executable X64MainBootStack.initial.

Definition Resume value sp input pins target first tail count called final out l last :=
  forall k stop left,
    drive readExecute k called last = Some (stop,left) -> BeforeRet called stop ->
    Finished value sp input pins target first tail (count+k)
      called final out l stop left.

Lemma finish f value sp input pins target first tail count entry final branch out l last old :
  StackTop sp ->
  Branched f 4194304 value sp input pins old entry final branch ->
  Request f value sp entry input pins final branch out l ->
  (AcceptRequest out -> Agreement input pins) ->
  let called := dispatched value (machine branch) out in
  drive readExecute count first tail = Some (called,last) ->
  Exit input pins final branch called target l ->
  Resume value sp input pins target first tail count called final out l last.
Proof.
  intros Top Select RequestAt Agree called Jump Finish k stop left Body Pre.
  destruct Select as (_ & _ & _ & _ & SP & _).
  destruct (proj2 Finish stop Pre) as (resumed & Ret & Frame & EndRun).
  destruct (EndRun left) as (m & result & remaining & Limit & Pop & Back & Full &
    Status & Stack & Mem & Code).
  assert (EndStack : regs result RSP = AguaLPhysicalLayout.address (sp+392)%nat).
  { rewrite Stack, SP. unfold AguaLPhysicalLayout.address. rewrite !AguaLGenLea.W_add_W. apply (f_equal W). lia. }
  exists resumed,m,result,remaining.
  split; [exact Ret|]. split; [exact Frame|]. split; [exact Limit|].
  split; [exact Pop|]. split; [exact Back|]. split.
  - exact (drive_more _ _ _ _ _ _ _ _ _
      (drive_more _ _ _ _ _ _ _ _ _ Jump Body) Full).
  - split; [exact EndStack|]. split.
    + rewrite EndStack, (@AguaLPhysicalLayout.address_value (sp+392)%nat Top), Nat2Z.inj_add. reflexivity.
    + split; [exact Mem|]. split; [exact Status|].
      exact (AguaLELFBufferedTrace.verdict _ _ _ _ _ _ _ _ _ _ _ RequestAt Agree Code).
Qed.

Definition Path f value sp input d target bits pins caller tail entry steps final rest next branch n out last l :=
  let first := State caller (site 4194304 1498871) in
  let called := dispatched value (machine branch) out in
  Entered f 4194304 value sp input d target bits caller tail entry /\
  U (regs entry R8) = Z.of_nat (allocBase 4194304 input) /\
  U (regs entry R8) mod 4096 = 0 /\ regs entry R9 = W regionSize /\
  BufferedABI 4194304 sp input pins checkerText entry /\
  CallerWords sp (regs d) target (dmem entry) /\
  drive readExecute 10 first tail = Some (State entry (startPC 4194304),tail) /\
  drive numericExecute steps (State entry (startPC 4194304)) tail = Some (final,rest) /\
  drive readExecute (10+steps) first tail = Some (final,rest) /\
  Protected f 4194304 value sp input pins (dmem d) (regs d) entry final /\
  drive readExecute (10+steps+10) first tail = Some (State next (printPC 4194304),rest) /\
  Nonvolatile (regs d) next /\
  drive readExecute (10+steps+(10+5)) first tail = Some (branch,skip (skip rest)) /\
  Branched f 4194304 value sp input pins (dmem d) entry final branch /\
  (n <= 25)%nat /\
  drive readExecute (10+steps+(10+5)+n) first tail = Some (out,last) /\
  drive readExecute (10+steps+(10+5)+n+1) first tail = Some (called,last) /\
  Request f value sp entry input pins final branch out l /\
  (AcceptRequest out -> Agreement input pins) /\
  Exit input pins final branch called target l /\
  Resume value sp input pins target first tail (10+steps+(10+5)+n+1)
    called final out l last.

Theorem from_main f value sp input d target bits :
  Image f -> InitialCode f -> FileRanges f -> Reserve 4194304 sp input ->
  Wide sp -> ArgumentsAt sp target d ->
  exists caller tail entry steps final rest next branch n out last l,
    Path f value sp input d target bits (filePins f)
      caller tail entry steps final rest next branch n out last l.
Proof.
  intros File Code Ranges Room Fit Args.
  pose proof (wide_top _ Fit) as Top.
  pose proof (proj1 File) as Guard.
  destruct (proj1 (whole_slices f checkerText Guard checker_extent))
    as [Binary _ _ Pins Size].
  destruct (entry_run f checkerText (filePins f) 4194304 value sp input d target bits
    Binary checker_extent Pins Size Code Ranges Room Fit Args)
    as (caller & tail & entry & Prefix & ABI & Preserved & Base & Aligned & Capacity).
  pose proof Prefix as (fallback & _ & closed0 & closed & q & left & _ & _ & Issue & _ & Tracked).
  pose proof (proj1 Issue) as Start.
  destruct (protected_return f 4194304 value sp input (filePins f) (dmem d) (regs d) target
    entry tail Guard Room Top Size Tracked ABI Preserved)
    as (steps & final & rest & Run & ProtectedRun).
  pose proof (X64MainMoves.drive_more readExecute 10 steps _ _ _ _ _ _ Start
    (lift_numeric _ _ _ _ Run)) as Check.
  pose proof (proj1 ProtectedRun) as Return.
  destruct (buffered_guard _ _ _ _ _ _ _ _ _ _ rest Guard (proj1 Room) Top ProtectedRun)
    as (next & branch & Tail & Restored & ToBranch & Choice).
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Check
    (lift_numeric _ _ _ _ Tail)) as Popped.
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Check
    (lift_numeric _ _ _ _ ToBranch)) as Reach.
  destruct (buffered_request _ _ _ _ _ _ _ _ _ rest File (proj1 Room) Top Return Choice)
    as (n & out & last & l & Cost & Emit & Dispatch & Asked).
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Reach Emit) as Send.
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Send Dispatch) as Jump.
  pose proof (buffered_exit _ _ _ _ _ _ _ _ _ _ target (dmem d)
    (proj2 (proj2 (proj2 Ranges))) Return Choice Asked (proj2 Preserved)) as Finish.
  assert (Small : Z.of_nat (List.length input) < halfModulus).
  { destruct Room as [(_ & _ & Bound) [Space _]]. unfold amount in Space.
    unfold wordModulus in Bound. unfold halfModulus. lia. }
  assert (Agree : AcceptRequest out -> Agreement input (filePins f)).
  { intro Accept. exact (AguaLELFLoadedSource.completed _ _ Small
      (proj2 (proj1 (proj1 (proj2 (proj1 Asked))) Accept))). }
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  unfold Path. cbv zeta.
  split; [exact Prefix|]. split; [exact Base|]. split; [exact Aligned|]. split; [exact Capacity|].
  split; [exact ABI|]. split; [exact Preserved|].
  split; [exact Start|]. split; [exact Run|]. split; [exact Check|]. split; [exact ProtectedRun|].
  split; [exact Popped|]. split; [exact Restored|]. split; [exact Reach|]. split; [exact Choice|].
  split; [exact Cost|]. split; [exact Send|]. split; [exact Jump|]. split; [exact Asked|].
  split; [exact Agree|]. split; [exact Finish|].
  exact (finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Top Choice Asked Agree Jump Finish).
Qed.

Definition Redirected f other sp input d target bits pins :=
  let value := stubs other in
  value 2642560 <> value 2642472 /\
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    Path f value sp input d target bits pins caller tail entry steps final rest next branch n out last l /\
    BeforeRet called called /\
    Finished value sp input pins target first tail (10+steps+(10+5)+n+1)
      called final out l called last.

Lemma demo_wide : Wide demoStack.
Proof. unfold Wide,wordModulus. rewrite Nat2Z.inj_add, demo_address. lia. Qed.

Theorem redirected f other input d target bits :
  Z.of_nat (List.length input) <= 35184368670344 ->
  Redirected (AguaLELFBootImage.executable (octet f)) other demoStack input
    (X64MainBootStack.initial demoStack target d) target bits (filePins f).
Proof.
  intro Size. rewrite <- (AguaLELFBootImage.pins f).
  destruct (AguaLELFBootImage.image (octet f)) as (File & Code & Ranges & _).
  destruct (from_main (AguaLELFBootImage.executable (octet f)) (stubs other) demoStack input
    (X64MainBootStack.initial demoStack target d) target bits File Code Ranges
    (proj1 (AguaLELFBufferedTrace.layout input Size)) demo_wide
    (proj1 (X64MainBootStack.arguments demoStack target d demo_wide)))
    as (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l & Trace).
  split; [exact (stubs_distinct other)|].
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|].
  unfold Path in Trace. cbv zeta in Trace.
  destruct Trace as (_ & _ & _ & _ & _ & Saved & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & RequestAt & _ & _ & Run).
  pose proof (at_stub _ _ _ _ _ _ _ _ _ _ _ _ Saved RequestAt) as Here.
  split; [exact Here|].
  pose proof (Run 0%nat (dispatched (stubs other) (machine branch) out) last eq_refl Here) as Done.
  rewrite Nat.add_0_r in Done. exact Done.
Qed.

End AguaLELFBootTrace.
Print Assumptions AguaLELFBootTrace.finish AguaLELFBootTrace.from_main
  AguaLELFBootTrace.redirected.
