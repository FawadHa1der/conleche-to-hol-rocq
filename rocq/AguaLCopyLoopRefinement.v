(** Source-array refinement of the actual guarded copy body. Compiler setup
    must establish the displayed pointer/end-slot invariant; the loop and
    its source heap update are proved together here. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare AguaL AguaLArrayMemory AguaLCompilerRead
  AguaLWordArrays AguaLCopyWordArrays AguaLCopyByteArrays AguaLBulkCopyMemory AguaLBulkCopyInvariant AguaLBulkCopyGuard.
Import ListNotations X64Words X64 X64Hoare AguaLArrayMemory AguaLCompilerRead
  AguaLWordArrays AguaLCopyWordArrays AguaLCopyByteArrays AguaLBulkCopyMemory AguaLBulkCopyInvariant AguaLBulkCopyGuard.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopyLoopRefinement.
Theorem guardedCopy64_refines bases h da di sa si n d begin finish endAddr endValue :
  WordArraysAt bases h (dmem d) -> WordArraysFit h -> WordArraysSeparated bases h ->
  U di+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h da)) ->
  U si+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h sa)) ->
  regs d RCX=wordPointer (bases sa) si -> regs d RDX=wordPointer (bases da) di ->
  CopyLoopPre 8 n d endAddr endValue ->
  Triple (guardedCopy Read64 8 begin finish endAddr) (fun t=>t=d)
    (fun t=>CopyLoopResult 8 n d (dmem t) t /\ WordArraysAt bases (AguaL.copy64 h da di sa si n) (dmem t)).
Proof.
  intros Arrays Fit Sep Dest Source CX DX Pre.
  destruct (@copy64_memory bases n h (dmem d) da di sa si Arrays Fit Sep Dest Source) as [final [Copy Result]].
  rewrite <-CX,<-DX in Copy.
  eapply triple_weaken; [intros t Eq; exact Eq| |exact (@guardedCopy_correct Read64 8 n begin finish endAddr d endValue final Copy Pre)].
  intros t Loop; rewrite (copy_loop_memory Loop); split; assumption.
Qed.
Theorem guardedCopy8w_refines bases h da di bs bp si n d begin finish endAddr endValue :
  WordArraysAt bases h (dmem d) -> WordArraysFit h -> WordArraysSeparated bases h ->
  BytesAt (dmem d) bs bp -> BytesWordsSeparated bases h bs bp -> Z.of_nat (List.length bs)<wordModulus ->
  U di+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h da)) -> U si+Z.of_nat n<=Z.of_nat (List.length bs) ->
  regs d RCX=bytePointer bp si -> regs d RDX=wordPointer (bases da) di ->
  CopyLoopPre 1 n d endAddr endValue ->
  Triple (guardedCopy Read8 1 begin finish endAddr) (fun t=>t=d)
    (fun t=>CopyLoopResult 1 n d (dmem t) t /\ WordArraysAt bases (AguaL.copy8w h da di bs si n) (dmem t) /\ BytesAt (dmem t) bs bp).
Proof.
  intros Arrays Fit Sep Bytes Apart BS Dest Source CX DX Pre.
  destruct (@copy8w_memory bases n h (dmem d) da di bs bp si Arrays Fit Sep Bytes Apart BS Dest Source) as [final [Copy Result]].
  rewrite <-CX,<-DX in Copy.
  eapply triple_weaken; [intros t Eq; exact Eq| |exact (@guardedCopy_correct Read8 1 n begin finish endAddr d endValue final Copy Pre)].
  intros t Loop; rewrite (copy_loop_memory Loop); split; assumption.
Qed.
Print Assumptions guardedCopy64_refines.
Print Assumptions guardedCopy8w_refines.
End AguaLCopyLoopRefinement.
