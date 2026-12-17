(** Execute from the actual phase-B CALL destination with the original
    code bytes in memory. Only the logical compiler run hides the image.
    Recover the result relative to the initial caller, including its R15. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Memory X64MemoryOwnership
  X64CodeOverlay X64LoadedExecution X64AbiOverlay X64AbiMemRelHidden
  X64InternalImage X64ExecutionBound X64NumericExecution
  X64ReplyRows X64ReplyRoute X64SeqHidden X64SeqHost
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiSequentialCall AguaLDriverSavedWords AguaLReturnedOverlay
  AguaLTrampolineExit
  AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Layout X64Memory X64MemoryOwnership
  X64CodeOverlay X64LoadedExecution X64AbiOverlay X64AbiMemRelHidden
  X64InternalImage X64ExecutionBound X64NumericExecution
  X64ReplyRows X64ReplyRoute X64SeqHidden X64SeqHost
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiSequentialCall AguaLDriverSavedWords AguaLReturnedOverlay
  AguaLTrampolineExit.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64SeqNumeric.

Local Opaque Nat.pow abiNeed checkerTable numericExecute.

Theorem second_numeric b base size ip pp sp input pins target original d m :
  0 <= b -> 2633170+b < wordModulus ->
  LoadedImage (checkerImage b) (dmem original) ->
  LoadedImage (checkerImage b) (dmem d) ->
  AbiImageApart (checkerImage b) base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  (drvNeed checkerTable <= size)%nat ->
  SeqCall checkerTable base size sp (donePC b) d ->
  MemRel (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) m (dmem d) ->
  DriverWords checkerTable base (regs original R15) target (dmem d) ->
  PreservesOwnership (dmem original) (dmem d) -> Saved base original d -> regs d RSI = W 0 ->
  Terminates numericExecute
    (fun s => LoadedImage (checkerImage b) (dmem (machine s)) /\
      SecondPost base sp original target (regs d RDX) m s)
    (State d (seqPC b)).
Proof.
  intros Low High Original Loaded Apart Call Need Seq Heap Words Own Same Zero.
  destruct (checker_host b Low High) as [h [Labels Encoding]].
  pose proof (@seq_call_need _ _ _ _ _ _ Seq) as Small.
  pose proof (abi_call_geometry checkerTable base size ip pp sp input pins target original
    Call Small) as Geometry.
  pose proof (second_host b h base size ip pp sp input pins target
    (hidden (checkerImage b) original) (hidden (checkerImage b) d) m Labels
    (abi_hidden _ _ _ _ _ _ _ _ _ _ Call Apart) Need
    (seq_hidden _ _ _ _ _ _ _ _ _ _ _ Apart Seq Need)
    (abi_memrel_hidden _ _ _ _ _ _ _ _ _ _ _ checker_abi_table_valid Geometry Apart Heap)
    (words_hidden _ _ _ _ _ _ _ _ _ original target d Apart Need Words)
    (ownership_hidden _ original d Own) Same Zero) as Static.
  refine (numeric_execution (hostExecutable h)
    (fun s => LoadedImage (checkerImage b) (dmem (machine s)) /\
      SecondPost base sp original target (regs d RDX) m s) _ _ _ (fun _ H => H)).
  refine (loaded_from_hidden (checkerImage b) _ (hostExecutable h) _ _ d (seqPC b)
    Encoding Loaded _ Static).
  intros s t Return Frame. split.
  - exact (overlay_loaded _ _ _ (proj2 (proj2 (proj2 (proj2 Frame))))).
  - exact (returned_overlay (checkerImage b) _ sp (hidden (checkerImage b) original)
      original target _ s t (hidden_overlay _ original Original) Frame Return).
Qed.
End X64SeqNumeric.
