(** Keep the return address and saved register data in the same
    existence proof as Reached. The weaker projection forgets the
    Kept property used to protect these words. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ExecutionBound X64ELFMapping
  X64OutputSteps X64CallerExecution X64MainLoop X64MainLoopRun X64MainMapRoute
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointWitness X64MainStreamFrame
  X64MainBufferedFrame X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainBufferedUpper X64MainEntryUpper.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ExecutionBound X64ELFMapping
  X64OutputSteps X64CallerExecution X64MainLoop X64MainLoopRun X64MainMapRoute
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointWitness X64MainStreamFrame
  X64MainBufferedFrame X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainBufferedUpper X64MainEntryUpper.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainSavedEntry.

Local Opaque W U store load readExecute preparedData preparedMemory origin.

Lemma saved_entry f text b value sp mode path desc input d bits rs target :
  CheckerFile f text -> FileRanges f -> Reserve b sp input -> jobs mode < 2 ->
  StackTop sp -> CallerWords sp rs target (dmem d) ->
  exists caller tail entry, Reached f b value sp mode path desc input d bits caller tail entry /\
    CallerWords sp rs target (dmem entry).
Proof.
  intros Binary (Begin & Growth & Region & File) Room Few TopBound Words.
  pose proof Room as (Stack & Resize & Extra).
  pose proof Stack as (Low & Above & Top).
  assert (Bound : Z.of_nat (sp+48) < wordModulus) by lia.
  assert (Limit : amount input < halfModulus) by
    (unfold halfModulus, wordModulus in *; lia).
  assert (MapSpace : placed b input + regionSize <= Z.of_nat sp) by lia.
  assert (Two : 2642696+b+2 <= Z.of_nat sp).
  { pose proof (amount_nonneg input). pose proof (placed_bounds b input). unfold regionSize in *. lia. }
  destruct (read_model f b sp mode desc input Low Bound File) as [Read Eof].
  pose proof (prepared_fallback f text b value sp mode path desc input d Binary Stack) as Initial.
  destruct (fallback_to_checker (statOne b sp) (mallocTwo b) (sample b input)
    (resizeSample b) (jointClose b sp) (pageMap b sp (amount input)) (redirect b)
    f b sp mode path desc (preparedMemory f b value sp mode input (dmem d))
    (preparedData f b value sp mode path desc input d) bits input
    Low Above Bound Initial Begin Growth Region Limit
    (one_report f b sp mode path desc Stack File)
    (two_buffer f b sp mode path desc Stack Two File) Read Eof
    (resize_model f b sp mode desc input Low Bound File Resize)
    (close_model f b sp mode desc input Stack File)
    (page_map_model f b sp mode input Stack MapSpace File)
    (hint_model f b sp input File))
    as (ptr & out & closed & pc & rest & base & entry & Front & Back & _ & Where & _ & Bytes & _).
  destruct (buffered_frame f b sp mode path desc input _ _ bits ptr out closed pc rest
    Stack Begin Initial Front) as [Ptr Frame]. subst ptr.
  destruct (region_frame f b sp mode input closed pc rest base entry
    Stack MapSpace Few Region Where Back)
    as (_ & caller & tail & CallPath & Issued & Saved).
  exists caller,tail,entry. split.
  2: { apply (move_words sp rs target (dmem d) (dmem entry) Words).
       intros x Range.
       rewrite (region_upper _ _ _ _ _ _ _ _ _ _ Stack TopBound Region Back x Range).
       rewrite (buffered_upper f b sp mode path desc input _ _ bits (arena b) out closed pc rest
         Stack TopBound Begin Initial Front x Range).
       exact (prepared_upper f text b value sp mode input (dmem d) Binary Room TopBound x Range). }
  exists out,closed,pc,rest.
  split; [exact Front|]. split; [exact CallPath|]. split; [exact Issued|].
  split; [exact Bytes|]. intros x Guard.
  assert (Before : (x < sp)%nat) by (destruct Guard; lia).
  rewrite (Saved x Before), (Frame x Guard). apply prepared_below; assumption.
Qed.

Theorem saved_abi f text pins b value sp mode path desc input d bits rs target :
  CheckerFile f text -> Z.of_nat (List.length text) = 1132694 ->
  FileAt f 12400 pins -> Z.of_nat (List.length pins) = 1441908 ->
  FileRanges f -> Reserve b sp input -> jobs mode < 2 ->
  StackTop sp -> CallerWords sp rs target (dmem d) ->
  exists caller tail entry,
    Reached f b value sp mode path desc input d bits caller tail entry /\
    BufferedABI b sp input pins text entry /\ CallerWords sp rs target (dmem entry).
Proof.
  intros Binary Size PinFile PinSize Ranges Room Few Top Words.
  destruct (saved_entry f text b value sp mode path desc input d bits rs target
    Binary Ranges Room Few Top Words) as (caller & tail & entry & Path & Preserved).
  exists caller,tail,entry. split; [exact Path|]. split; [|exact Preserved].
  destruct Path as (out & closed & pc & rest & _ & _ & Call & Bytes & Frame).
  exact (buffered_abi f text pins b value sp mode input (dmem d) caller tail entry
    Binary Size PinFile PinSize Room Frame Call Bytes).
Qed.

Theorem saved_abi_page f text pins b value sp mode path desc input d bits rs target :
  CheckerFile f text -> Z.of_nat (List.length text) = 1132694 ->
  FileAt f 12400 pins -> Z.of_nat (List.length pins) = 1441908 ->
  FileRanges f -> Reserve b sp input -> jobs mode < 2 ->
  StackTop sp -> CallerWords sp rs target (dmem d) ->
  exists caller tail entry,
    Reached f b value sp mode path desc input d bits caller tail entry /\
    BufferedABI b sp input pins text entry /\ CallerWords sp rs target (dmem entry) /\
    U (regs entry R8) = Z.of_nat (allocBase b input) /\
    U (regs entry R8) mod 4096 = 0 /\ regs entry R9 = W regionSize.
Proof.
  intros Binary Size PinFile PinSize Ranges Room Few Top Words.
  destruct (saved_abi f text pins b value sp mode path desc input d bits rs target
    Binary Size PinFile PinSize Ranges Room Few Top Words)
    as (caller & tail & entry & Path & ABI & Saved).
  exists caller,tail,entry. split; [exact Path|]. split; [exact ABI|]. split; [exact Saved|].
  exact (reached_page _ _ _ _ _ _ _ _ _ _ _ _ _ Room Path).
Qed.

End X64MainSavedEntry.
Print Assumptions X64MainSavedEntry.saved_abi X64MainSavedEntry.saved_abi_page.
