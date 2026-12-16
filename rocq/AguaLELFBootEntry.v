(** Bridge the actual first-stat branch to the reader without
    changing the machine state. The reader, resizer, mapping and hint
    replies use the explicit existing service models. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ExecutionBound X64ELFMapping
  X64OutputSteps X64CallerExecution X64MainLoop X64MainLoopRun X64MainMapRoute
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointWitness X64MainStreamFrame
  X64MainBufferedFrame X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainBufferedUpper X64MainEntryUpper
  X64MainBootFrame AguaLELFBootImage AguaLELFBootCalls AguaLELFReturnTrace
  AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ExecutionBound X64ELFMapping
  X64OutputSteps X64CallerExecution X64MainLoop X64MainLoopRun X64MainMapRoute
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointWitness X64MainStreamFrame
  X64MainBufferedFrame X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainBufferedUpper X64MainEntryUpper
  X64MainBootFrame AguaLELFBootImage AguaLELFBootCalls AguaLELFReturnTrace
  AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBootEntry.

Local Opaque W U store load readExecute origin.

Definition FromFallback f b value sp mode path desc input old fallback bits caller tail entry :=
  exists out closed pc rest,
    Buffered f b sp mode path desc input fallback bits (arena b) out closed pc rest /\
    AtCaller f b sp mode input closed pc rest caller tail /\
    IssuedSerial b sp mode input caller tail entry /\
    BytesAt (dmem entry) (arena b) input /\
    Tracks f b value sp input old entry.

Lemma read_entry f b value sp mode path desc input old fallback bits rs target :
  FileRanges f -> Reserve b sp input -> jobs mode < 2 -> StackTop sp ->
  Fallback f b sp mode path desc (dmem fallback) fallback ->
  CallerWords sp rs target (dmem fallback) ->
  (forall x, (x < sp)%nat -> dmem fallback (AguaLPhysicalLayout.address x) =
    origin f b value sp input old (AguaLPhysicalLayout.address x)) ->
  exists caller tail entry,
    FromFallback f b value sp mode path desc input old fallback bits caller tail entry /\
    CallerWords sp rs target (dmem entry).
Proof.
  intros (Begin & Growth & Region & File) Room Few TopBound Initial Words Below.
  pose proof Room as (Stack & Resize & Extra).
  pose proof Stack as (Low & Above & Top).
  assert (Bound : Z.of_nat (sp+48) < wordModulus) by lia.
  assert (Limit : amount input < halfModulus) by
    (unfold halfModulus, wordModulus in *; lia).
  assert (MapSpace : placed b input + regionSize <= Z.of_nat sp) by lia.
  assert (Two : 2642696+b+2 <= Z.of_nat sp).
  { pose proof (amount_nonneg input). pose proof (placed_bounds b input). unfold regionSize in *. lia. }
  destruct (read_model f b sp mode desc input Low Bound File) as [Read Eof].
  destruct (fallback_to_checker (statOne b sp) (mallocTwo b) (sample b input)
    (resizeSample b) (jointClose b sp) (pageMap b sp (amount input)) (redirect b)
    f b sp mode path desc (dmem fallback) fallback bits input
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
  2: { apply (move_words sp rs target (dmem fallback) (dmem entry) Words).
       intros x Range.
       rewrite (region_upper _ _ _ _ _ _ _ _ _ _ Stack TopBound Region Back x Range).
       rewrite (buffered_upper f b sp mode path desc input _ _ bits (arena b) out closed pc rest
         Stack TopBound Begin Initial Front x Range).
       reflexivity. }
  exists out,closed,pc,rest.
  split; [exact Front|]. split; [exact CallPath|]. split; [exact Issued|].
  split; [exact Bytes|]. intros x Guard.
  assert (Before : (x < sp)%nat) by (destruct Guard; lia).
  rewrite (Saved x Before), (Frame x Guard). exact (Below x Before).
Qed.


Definition Entered f b value sp input d target bits caller tail entry :=
  exists fallback,
    AguaLELFBootCalls.Prefix f b value sp input d target bits fallback /\
    FromFallback f b value sp (W 0) (filename sp) (W 3) input (dmem d)
      fallback (afterStat bits) caller tail entry.

Theorem entry_run f text pins b value sp input d target bits :
  CheckerFile f text -> Z.of_nat (List.length text) = 1132694 ->
  FileAt f 12400 pins -> Z.of_nat (List.length pins) = 1441908 ->
  InitialCode f -> FileRanges f -> Reserve b sp input ->
  Wide sp -> ArgumentsAt sp target d ->
  exists caller tail entry,
    Entered f b value sp input d target bits caller tail entry /\
    BufferedABI b sp input pins text entry /\
    CallerWords sp (regs d) target (dmem entry) /\
    U (regs entry R8) = Z.of_nat (allocBase b input) /\
    U (regs entry R8) mod 4096 = 0 /\ regs entry R9 = W regionSize.
Proof.
  intros Binary Size PinFile PinSize Code Ranges Room Fit Args.
  destruct (to_fallback f text b value sp input d target bits Binary Code Ranges Room Fit Args)
    as (fallback & Front & Initial & Saved & Below).
  destruct (read_entry f b value sp (W 0) (filename sp) (W 3) input (dmem d)
    fallback (afterStat bits) (regs d) target Ranges Room default_jobs (wide_top _ Fit)
    Initial Saved Below) as (caller & tail & entry & Path & Words).
  exists caller,tail,entry. split; [exists fallback; exact (conj Front Path)|].
  destruct Path as (out & closed & pc & rest & _ & _ & Call & Bytes & Frame).
  split; [exact (buffered_abi f text pins b value sp (W 0) input (dmem d) caller tail entry
    Binary Size PinFile PinSize Room Frame Call Bytes)|].
  split; [exact Words|]. split; [|exact (issued_page _ _ _ _ _ _ _ Call)].
  destruct Call as (_ & (_ & _ & _ & _ & Base & _) & _).
  destruct Room as [(Low & _ & Limit) [_ Space]].
  rewrite Base, (alloc_base _ _ Low), U_W.
  apply Z.mod_small. pose proof (amount_nonneg input). pose proof (placed_bounds b input).
  unfold regionSize in *. lia.
Qed.

End AguaLELFBootEntry.
Print Assumptions AguaLELFBootEntry.read_entry AguaLELFBootEntry.entry_run.
