(** Source byte pointer and destination word pointer setup in exact
    copy8w order, preserving RCX across destination setup. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame AguaLCompileExpr AguaLHeapView AguaLRomRead
  AguaLCompileContext AguaLAllocationFacts AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLCopyWordPointers
  AguaLCopyByteArrays AguaLBulkByteSetup AguaLGenContract.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame AguaLCompileExpr AguaLHeapView AguaLRomRead
  AguaLCompileContext AguaLAllocationFacts AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLCopyWordPointers
  AguaLCopyByteArrays AguaLBulkByteSetup AguaLGenContract.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopyMixedPointers.
Definition copyMixedPointers c da di s si n := byteSetup c s si n++wordSetup c RDX da di n.
Theorem copyMixedPointers_correct c w l da di s si n d ad ai aj count : AllocationGood c ->
  ByteSetupInputs c w l d s si n aj count -> U aj+U count<=sourceLength l s ->
  WordSetupPre c w l d da di n ad ai count ->
  Triple (copyMixedPointers c da di s si n) (fun t=>t=d)
    (fun t=>CopyPointersResult d (bytePointer (sourceBaseWord (exprContext c) w d s) aj) (wordPointer (wordBase w ad) ai) t).
Proof.
  intros Good Source Bound Dest; unfold copyMixedPointers; eapply triple_bind;
    [exact (@byteSetup_correct c w l s si n d aj count Good Source Bound)|].
  intros mid SourceResult; eapply triple_weaken; [intros t Eq; exact Eq| |apply (@word_setup_pre_correct c w l RDX da di n mid ad ai count);
    [exact Good|unfold scratch; auto|discriminate|]].
  - intros t DestResult; constructor.
    + eapply rf_weaken with (A:=regUnion (pointerRegs RCX) (pointerRegs RDX));
        [intros r [[A|B]|[A|B]]; [left|right; left|left|right; right]; assumption|].
      exact (rf_trans (pointer_frame SourceResult) (pointer_frame DestResult)).
    + rewrite (rf_regs (pointer_frame DestResult) RCX ltac:(unfold pointerRegs,regUnion,oneReg; intuition discriminate));
        exact (pointer_register SourceResult).
    + exact (pointer_register DestResult).
  - eapply word_setup_pre_frame with (A:=pointerRegs RCX); [exact Good|apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame SourceResult)|exact Dest].
Qed.
Print Assumptions copyMixedPointers_correct.
End AguaLCopyMixedPointers.
