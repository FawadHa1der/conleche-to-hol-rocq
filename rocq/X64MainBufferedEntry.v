(** Link the service-parametrized buffered prefix to the serial
    checker's actual machine state. Retain the precise last CALL,
    the preceding 180 visits and the same residual choice stream. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ExecutionBound X64ELFMapping
  X64OutputSteps X64CallerExecution X64MainLoop X64MainLoopRun X64MainMapRoute
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointWitness X64MainStreamFrame
  X64MainBufferedFrame X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ExecutionBound X64ELFMapping
  X64OutputSteps X64CallerExecution X64MainLoop X64MainLoopRun X64MainMapRoute
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointWitness X64MainStreamFrame
  X64MainBufferedFrame X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBufferedEntry.

Definition Reached f b value sp mode path desc input d bits caller tail entry :=
  exists out closed pc rest,
    Buffered f b sp mode path desc input
      (preparedData f b value sp mode path desc input d) bits (arena b) out closed pc rest /\
    AtCaller f b sp mode input closed pc rest caller tail /\
    IssuedSerial b sp mode input caller tail entry /\
    BytesAt (dmem entry) (arena b) input /\
    Tracks f b value sp input (dmem d) entry.

Local Opaque W U store load readExecute preparedData preparedMemory origin.

Lemma reached f text b value sp mode path desc input d bits :
  CheckerFile f text -> FileRanges f -> Reserve b sp input -> jobs mode < 2 ->
  exists caller tail entry, Reached f b value sp mode path desc input d bits caller tail entry.
Proof.
  intros Binary (Begin & Growth & Region & File) (Stack & Resize & Extra) Few.
  pose proof Stack as (Low & Above & Top).
  assert (Bound : Z.of_nat (sp+48) < wordModulus) by lia.
  assert (Limit : amount input < halfModulus) by
    (unfold halfModulus, wordModulus in *; lia).
  assert (MapSpace : 2642696+b + 2*regionSize + amount input <= Z.of_nat sp)
    by (unfold placed in Extra; lia).
  assert (Two : 2642696+b+2 <= Z.of_nat sp).
  { pose proof (amount_nonneg input). unfold regionSize in MapSpace. lia. }
  destruct (read_model f b sp mode desc input Low Bound File) as [Read Eof].
  pose proof (prepared_fallback f text b value sp mode path desc input d Binary Stack) as Initial.
  destruct (fallback_to_checker (statOne b sp) (mallocTwo b) (sample b input)
    (resizeSample b) (jointClose b sp) (jointMap b sp (amount input)) (redirect b)
    f b sp mode path desc (preparedMemory f b value sp mode input (dmem d))
    (preparedData f b value sp mode path desc input d) bits input
    Low Above Bound Initial Begin Growth Region Limit
    (one_report f b sp mode path desc Stack File)
    (two_buffer f b sp mode path desc Stack Two File) Read Eof
    (resize_model f b sp mode desc input Low Bound File Resize)
    (close_model f b sp mode desc input Stack File)
    (map_model f b sp mode input Stack MapSpace File)
    (hint_model f b sp input File))
    as (ptr & out & closed & pc & rest & base & entry & Front & Back & _ & Where & _ & Bytes & _).
  destruct (buffered_frame f b sp mode path desc input _ _ bits ptr out closed pc rest
    Stack Begin Initial Front) as [Ptr Frame]. subst ptr.
  destruct (region_frame f b sp mode input closed pc rest base entry
    Stack ltac:(lia) Few Region Where Back)
    as (_ & caller & tail & CallPath & Issued & Saved).
  exists caller,tail,entry,out,closed,pc,rest.
  split; [exact Front|]. split; [exact CallPath|]. split; [exact Issued|].
  split; [exact Bytes|]. intros x Guard.
  assert (Before : (x < sp)%nat) by (destruct Guard; lia).
  rewrite (Saved x Before), (Frame x Guard). apply prepared_below; assumption.
Qed.

Theorem buffered_entry f text pins b value sp mode path desc input d bits :
  CheckerFile f text -> Z.of_nat (List.length text) = 1132694 ->
  FileAt f 12400 pins -> Z.of_nat (List.length pins) = 1441908 ->
  FileRanges f -> Reserve b sp input -> jobs mode < 2 ->
  exists caller tail entry,
    Reached f b value sp mode path desc input d bits caller tail entry /\
    BufferedABI b sp input pins text entry.
Proof.
  intros Binary Size PinFile PinSize Ranges Room Few.
  destruct (reached f text b value sp mode path desc input d bits Binary Ranges Room Few)
    as (caller & tail & entry & Path).
  exists caller,tail,entry. split; [exact Path|].
  destruct Path as (out & closed & pc & rest & _ & _ & Call & Bytes & Frame).
  exact (buffered_abi f text pins b value sp mode input (dmem d) caller tail entry
    Binary Size PinFile PinSize Room Frame Call Bytes).
Qed.

Local Opaque demoStack.
Lemma demo_reserve : Reserve 4194304 demoStack pairInput.
Proof.
  split; [exact (proj1 demo_bounds)|].
  rewrite demo_address. unfold placed,regionSize.
  change (2642696+4194304+2*2 <= 70368744177688 /\
    2642696+4194304+6253472382992+2+6253472382992+24 <= 70368744177688). lia.
Qed.

Lemma single_job : jobs (W 1) < 2.
Proof. unfold jobs. rewrite U_W. change (1 < 2). lia. Qed.

End X64MainBufferedEntry.
Print Assumptions X64MainBufferedEntry.reached X64MainBufferedEntry.buffered_entry
  X64MainBufferedEntry.demo_reserve X64MainBufferedEntry.single_job.
