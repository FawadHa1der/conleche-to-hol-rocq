(** Decoded branches after the initial JE, including the two exit class
    comparisons. Every branch destination is computed from a disp8. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputDispatch.


Lemma run_branchResource b d bits : Loaded (dmem d) b ->
  Step b 1499831 d bits (if test CE (status d) then 1499879 else 1499833) d bits.
Proof.
  intro Code. refine (conditional b 1499831 1499833 1499879 46 d bits branchResource CE
    _ eq_refl eq_refl _ _ (at_branchResource _ _ Code)).
  - cbn [branchResource List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1499831).
    change ((if X64Words.eqb (add (offset p 2) (W 46)) (add (offset p 2) (W 46))
      then Some (JumpIf CE EmptyString,2%nat) else None) = Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma run_branchTagged b d bits : Loaded (dmem d) b ->
  Step b 1499836 d bits (if test CNE (status d) then 1499896 else 1499838) d bits.
Proof.
  intro Code. refine (conditional b 1499836 1499838 1499896 58 d bits branchTagged CNE
    _ eq_refl eq_refl _ _ (at_branchTagged _ _ Code)).
  - cbn [branchTagged List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1499836).
    change ((if X64Words.eqb (add (offset p 2) (W 58)) (add (offset p 2) (W 58))
      then Some (JumpIf CNE EmptyString,2%nat) else None) = Some (JumpIf CNE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma run_branchUnknown b d bits : Loaded (dmem d) b ->
  Step b 1499915 d bits (if test CA (status d) then 1499933 else 1499917) d bits.
Proof.
  intro Code. refine (conditional b 1499915 1499917 1499933 16 d bits branchUnknown CA
    _ eq_refl eq_refl _ _ (at_branchUnknown _ _ Code)).
  - cbn [branchUnknown List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1499915).
    change ((if X64Words.eqb (add (offset p 2) (W 16)) (add (offset p 2) (W 16))
      then Some (JumpIf CA EmptyString,2%nat) else None) = Some (JumpIf CA EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma run_branchDecline b d bits : Loaded (dmem d) b ->
  Step b 1499964 d bits (if test CE (status d) then 1499992 else 1499966) d bits.
Proof.
  intro Code. refine (conditional b 1499964 1499966 1499992 26 d bits branchDecline CE
    _ eq_refl eq_refl _ _ (at_branchDecline _ _ Code)).
  - cbn [branchDecline List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1499964).
    change ((if X64Words.eqb (add (offset p 2) (W 26)) (add (offset p 2) (W 26))
      then Some (JumpIf CE EmptyString,2%nat) else None) = Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma run_branchError b d bits : Loaded (dmem d) b ->
  Step b 1499969 d bits (if test CNE (status d) then 1500013 else 1499971) d bits.
Proof.
  intro Code. refine (conditional b 1499969 1499971 1500013 42 d bits branchError CNE
    _ eq_refl eq_refl _ _ (at_branchError _ _ Code)).
  - cbn [branchError List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1499969).
    change ((if X64Words.eqb (add (offset p 2) (W 42)) (add (offset p 2) (W 42))
      then Some (JumpIf CNE EmptyString,2%nat) else None) = Some (JumpIf CNE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Definition compared d r z := setFlags d (subFlags (regs d r) (W z) (sub (regs d r) (W z))).
Definition tested d r (bits : Bits) := setFlags d (fromResult (regs d r) false (bits 0%nat) false).
Definition smallCmp d z := setFlags d (cmpFlags32 (lo32 (U (regs d RAX))) (lo32 z)).

Lemma run_compareResource b d bits : Loaded (dmem d) b ->
  Step b 1499827 d bits 1499831 (compared d RSI 1) (bits).
Proof.
  intro Code. refine (regular_step b 1499827 1499831 d bits compareResource (Cmp (Reg RSI) (Imm 1)) 4
    _ _ _ eq_refl _ _ (at_compareResource _ _ Code)).
  - cbn [compareResource List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. rewrite readReg64. reflexivity.
Qed.

Lemma run_testStatus b d bits : Loaded (dmem d) b ->
  Step b 1499833 d bits 1499836 (tested d RSI bits) (skip bits).
Proof.
  intro Code. refine (extra_step b 1499833 1499836 d bits testStatus (TestSelf RSI) 3
    _ _ _ eq_refl _ _ _ (at_testStatus _ _ Code)).
  - cbn [testStatus List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma run_compareReason b d bits : Loaded (dmem d) b ->
  Step b 1499908 d bits 1499915 (compared d RDI 639) (bits).
Proof.
  intro Code. refine (regular_step b 1499908 1499915 d bits compareReason (Cmp (Reg RDI) (Imm 639)) 7
    _ _ _ eq_refl _ _ (at_compareReason _ _ Code)).
  - cbn [compareReason List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. rewrite readReg64. reflexivity.
Qed.

Lemma run_testReason b d bits : Loaded (dmem d) b ->
  Step b 1499940 d bits 1499943 (tested d RCX bits) (skip bits).
Proof.
  intro Code. refine (extra_step b 1499940 1499943 d bits testReason (TestSelf RCX) 3
    _ _ _ eq_refl _ _ _ (at_testReason _ _ Code)).
  - cbn [testReason List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma run_compareDecline b d bits : Loaded (dmem d) b ->
  Step b 1499961 d bits 1499964 (smallCmp d 2) (bits).
Proof.
  intro Code. refine (extra_step b 1499961 1499964 d bits compareDecline (Cmp32 RAX 2) 3
    _ _ _ eq_refl _ _ _ (at_compareDecline _ _ Code)).
  - cbn [compareDecline List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma run_compareReject b d bits : Loaded (dmem d) b ->
  Step b 1499966 d bits 1499969 (smallCmp d 1) (bits).
Proof.
  intro Code. refine (extra_step b 1499966 1499969 d bits compareReject (Cmp32 RAX 1) 3
    _ _ _ eq_refl _ _ _ (at_compareReject _ _ Code)).
  - cbn [compareReject List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

End X64OutputDispatch.
Print Assumptions X64OutputDispatch.run_branchResource X64OutputDispatch.run_testStatus.
