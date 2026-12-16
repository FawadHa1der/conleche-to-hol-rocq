(** One output call boundary for all post-JE paths, including reason words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64ELFMapping X64OutputFrame X64OutputReason X64OutputTable X64OutputTagged.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64ELFMapping X64OutputFrame X64OutputReason X64OutputTable X64OutputTagged.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputBoundary.

Definition Output b d after :=
  if accepted (regs d RDI) (regs d RSI) then OutputAt b 2633632 1499875 10639 d after
  else if X64Words.eqb (regs d RSI) (W 1) then OutputAt b 2633632 1499891 11070 d after
  else if X64Words.eqb (regs d RSI) (W 0) then
    OutputAt b 2633456 1499858 4713 d after /\
      regs (machine after) RSI = regs d RDI /\ regs (machine after) RAX = W 0
  else TaggedOutput b d after.

Lemma output_loaded f b m : ImageAt f b m -> FileAt f 1495731 outputText -> Loaded m b.
Proof.
  intros Image Slice. unfold Loaded.
  refine (to_bytes f b m 1499827 1495731 outputText Image Slice _).
  intros i Bound. pose proof output_size. unfold Offsets. lia.
Qed.

Theorem print_output f b branch bits :
  pc branch = destination b (regs (machine branch) RDI) (regs (machine branch) RSI) ->
  ImageAt f b (dmem (machine branch)) ->
  Ready (machine branch) -> FileAt f 1495731 outputText ->
  exists n after rest, (n <= 25)%nat /\
    drive outputExecute n branch bits = Some (after,rest) /\
    Output b (machine branch) after.
Proof.
  destruct branch as [d p]. cbn [machine pc].
  intros PC Image Slot Slice. subst p. pose proof (output_loaded _ _ _ Image Slice) as Code.
  destruct (accepted (regs d RDI) (regs d RSI)) eqn:Take.
  - destruct (accept_output b d bits Code Slot Take) as (out & Run & Verdict).
    exists 2%nat,out,bits. split; [lia|]. split; [exact Run|].
    unfold Output. rewrite Take. exact Verdict.
  - destruct (X64Words.eqb (regs d RSI) (W 1)) eqn:Resource.
    + destruct (resource_output b d bits Code Slot Take (proj1 (X64Words.eqb_spec _ _) Resource))
        as (out & Run & Verdict).
      exists 4%nat,out,bits. split; [lia|]. split; [exact Run|].
      unfold Output. rewrite Take,Resource. exact Verdict.
    + pose proof (proj1 (X64Words.eqb_false _ _) Resource) as Live.
      destruct (X64Words.eqb (regs d RSI) (W 0)) eqn:Status.
      * destruct (ok_output b d bits Code Slot Take Live (proj1 (X64Words.eqb_spec _ _) Status))
          as (out & Run & Verdict).
        exists 9%nat,out,(skip (skip bits)). split; [lia|]. split; [exact Run|].
        unfold Output. rewrite Take,Resource,Status. exact Verdict.
      * destruct (tagged_output f b d bits Code Slot Image Take Live
          (proj1 (X64Words.eqb_false _ _) Status)) as (n & out & Bound & Run & Verdict).
        exists n,out,(skip (skip (skip (skip (skip (skip bits)))))).
        split; [exact Bound|]. split; [exact Run|].
        unfold Output. rewrite Take,Resource,Status. exact Verdict.
Qed.

Definition returnPoint b d :=
  site b (if accepted (regs d RDI) (regs d RSI) then 1499875
          else if X64Words.eqb (regs d RSI) (W 1) then 1499891
          else if X64Words.eqb (regs d RSI) (W 0) then 1499858
          else resumeAt (tag (regs d RDI))).

Definition expectedStatus d :=
  if accepted (regs d RDI) (regs d RSI) then 0
  else if X64Words.eqb (regs d RSI) (W 1) then 3
  else if X64Words.eqb (regs d RSI) (W 0) then 3
  else if tag (regs d RDI) =? 2 then 2
  else if tag (regs d RDI) =? 1 then 1 else 3.

Lemma output_frame b d after :
  Output b d after ->
  dmem (machine after) = store 8 (dmem d) (callSP d) (U (returnPoint b d)).
Proof.
  unfold Output,returnPoint.
  destruct (accepted (regs d RDI) (regs d RSI)); [intros [_ [_ [_ [_ Mem]]]];exact Mem|].
  destruct (X64Words.eqb (regs d RSI) (W 1)); [intros [_ [_ [_ [_ Mem]]]];exact Mem|].
  destruct (X64Words.eqb (regs d RSI) (W 0)); intros [[_ [_ [_ [_ Mem]]]] _]; exact Mem.
Qed.

Lemma next_return b d after :
  Output b d after ->
  regs (machine after) RSP = callSP d /\
  load 8 (dmem (machine after)) (callSP d) = Some (U (returnPoint b d)).
Proof.
  unfold Output,returnPoint.
  destruct (accepted (regs d RDI) (regs d RSI)); [intros [_ [_ [SP [Read _]]]];exact (conj SP Read)|].
  destruct (X64Words.eqb (regs d RSI) (W 1)); [intros [_ [_ [SP [Read _]]]];exact (conj SP Read)|].
  destruct (X64Words.eqb (regs d RSI) (W 0)); intros [[_ [_ [SP [Read _]]]] _]; exact (conj SP Read).
Qed.

End X64OutputBoundary.
Print Assumptions X64OutputBoundary.print_output X64OutputBoundary.next_return X64OutputBoundary.output_frame.
