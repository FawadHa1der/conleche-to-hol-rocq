(** Relocated argument setup and actual CALL instructions. The PLT
    addresses, C string addresses and stack return words are explicit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputCalls.

Definition Ready d := exists v, load 8 (dmem d) (callSP d) = Some v.
Definition zeroState d (bits : Bits) := narrowResult d RAX 0 (bits 0%nat).

Lemma clear_step b a k d bits :
  a + 2 = k -> BytesAt (dmem d) (site b a) clearOk ->
  Step b a d bits k (zeroState d bits) (skip bits).
Proof.
  intro Width. refine (extra_step b a k d bits clearOk (Zero32 RAX) 2 _ _ _ Width _ _ _).
  - cbn [clearOk List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma run_formatOk b d bits : Loaded (dmem d) b ->
  Step b 1499838 d bits 1499845 (setReg d RAX (site b 4713)) bits.
Proof.
  intro Code. refine (lea_step b 1499838 1499845 d bits formatOk RAX (-1495132) 4713
    _ eq_refl eq_refl _ _ (at_formatOk _ _ Code)).
  - cbn [formatOk List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_callOk b d bits : Loaded (dmem d) b -> Ready d ->
  Step b 1499853 d bits 2633456 (callState d (site b 1499858)) bits.
Proof.
  intros Code Slot. exact (direct_call b 1499853 1499858 2633456 1133598 d bits
    [B 30; B 76; B 17; B 0] eq_refl eq_refl eq_refl eq_refl Slot (at_callOk _ _ Code)).
Qed.

Lemma run_formatAccept b d bits : Loaded (dmem d) b ->
  Step b 1499863 d bits 1499870 (setReg d RDI (site b 10639)) bits.
Proof.
  intro Code. refine (lea_step b 1499863 1499870 d bits formatAccept RDI (-1489231) 10639
    _ eq_refl eq_refl _ _ (at_formatAccept _ _ Code)).
  - cbn [formatAccept List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_callAccept b d bits : Loaded (dmem d) b -> Ready d ->
  Step b 1499870 d bits 2633632 (callState d (site b 1499875)) bits.
Proof.
  intros Code Slot. exact (direct_call b 1499870 1499875 2633632 1133757 d bits
    [B 189; B 76; B 17; B 0] eq_refl eq_refl eq_refl eq_refl Slot (at_callAccept _ _ Code)).
Qed.

Lemma run_formatResource b d bits : Loaded (dmem d) b ->
  Step b 1499879 d bits 1499886 (setReg d RDI (site b 11070)) bits.
Proof.
  intro Code. refine (lea_step b 1499879 1499886 d bits formatResource RDI (-1488816) 11070
    _ eq_refl eq_refl _ _ (at_formatResource _ _ Code)).
  - cbn [formatResource List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_callResource b d bits : Loaded (dmem d) b -> Ready d ->
  Step b 1499886 d bits 2633632 (callState d (site b 1499891)) bits.
Proof.
  intros Code Slot. exact (direct_call b 1499886 1499891 2633632 1133741 d bits
    [B 173; B 76; B 17; B 0] eq_refl eq_refl eq_refl eq_refl Slot (at_callResource _ _ Code)).
Qed.

Lemma run_reasonTable b d bits : Loaded (dmem d) b ->
  Step b 1499917 d bits 1499924 (setReg d RSI (site b 1454308)) bits.
Proof.
  intro Code. refine (lea_step b 1499917 1499924 d bits reasonTable RSI (-45616) 1454308
    _ eq_refl eq_refl _ _ (at_reasonTable _ _ Code)).
  - cbn [reasonTable List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_unknownPtr b d bits : Loaded (dmem d) b ->
  Step b 1499933 d bits 1499940 (setReg d RDX (site b 8473)) bits.
Proof.
  intro Code. refine (lea_step b 1499933 1499940 d bits unknownPtr RDX (-1491467) 8473
    _ eq_refl eq_refl _ _ (at_unknownPtr _ _ Code)).
  - cbn [unknownPtr List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_emptyPtr b d bits : Loaded (dmem d) b ->
  Step b 1499943 d bits 1499950 (setReg d RCX (site b 4286)) bits.
Proof.
  intro Code. refine (lea_step b 1499943 1499950 d bits emptyPtr RCX (-1495664) 4286
    _ eq_refl eq_refl _ _ (at_emptyPtr _ _ Code)).
  - cbn [emptyPtr List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_separatorPtr b d bits : Loaded (dmem d) b ->
  Step b 1499950 d bits 1499957 (setReg d RSI (site b 11080)) bits.
Proof.
  intro Code. refine (lea_step b 1499950 1499957 d bits separatorPtr RSI (-1488877) 11080
    _ eq_refl eq_refl _ _ (at_separatorPtr _ _ Code)).
  - cbn [separatorPtr List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_formatReject b d bits : Loaded (dmem d) b ->
  Step b 1499971 d bits 1499978 (setReg d RDI (site b 4051)) bits.
Proof.
  intro Code. refine (lea_step b 1499971 1499978 d bits formatReject RDI (-1495927) 4051
    _ eq_refl eq_refl _ _ (at_formatReject _ _ Code)).
  - cbn [formatReject List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_callReject b d bits : Loaded (dmem d) b -> Ready d ->
  Step b 1499980 d bits 2633456 (callState d (site b 1499985)) bits.
Proof.
  intros Code Slot. exact (direct_call b 1499980 1499985 2633456 1133471 d bits
    [B 159; B 75; B 17; B 0] eq_refl eq_refl eq_refl eq_refl Slot (at_callReject _ _ Code)).
Qed.

Lemma run_formatDecline b d bits : Loaded (dmem d) b ->
  Step b 1499992 d bits 1499999 (setReg d RDI (site b 10259)) bits.
Proof.
  intro Code. refine (lea_step b 1499992 1499999 d bits formatDecline RDI (-1489740) 10259
    _ eq_refl eq_refl _ _ (at_formatDecline _ _ Code)).
  - cbn [formatDecline List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_callDecline b d bits : Loaded (dmem d) b -> Ready d ->
  Step b 1500001 d bits 2633456 (callState d (site b 1500006)) bits.
Proof.
  intros Code Slot. exact (direct_call b 1500001 1500006 2633456 1133450 d bits
    [B 138; B 75; B 17; B 0] eq_refl eq_refl eq_refl eq_refl Slot (at_callDecline _ _ Code)).
Qed.

Lemma run_formatError b d bits : Loaded (dmem d) b ->
  Step b 1500013 d bits 1500020 (setReg d RDI (site b 4241)) bits.
Proof.
  intro Code. refine (lea_step b 1500013 1500020 d bits formatError RDI (-1495779) 4241
    _ eq_refl eq_refl _ _ (at_formatError _ _ Code)).
  - cbn [formatError List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
Qed.

Lemma run_callError b d bits : Loaded (dmem d) b -> Ready d ->
  Step b 1500022 d bits 2633456 (callState d (site b 1500027)) bits.
Proof.
  intros Code Slot. exact (direct_call b 1500022 1500027 2633456 1133429 d bits
    [B 117; B 75; B 17; B 0] eq_refl eq_refl eq_refl eq_refl Slot (at_callError _ _ Code)).
Qed.

Lemma send_Accept b d bits : Loaded (dmem d) b -> Ready d ->
  drive outputExecute 2 (State d (site b 1499863)) bits =
    Some (State (callState (setReg d RDI (site b 10639)) (site b 1499875)) (site b 2633632),bits).
Proof.
  intros Code Slot.
  pose proof (run_formatAccept b d bits Code) as Arg.
  set (a := (setReg d RDI (site b 10639))).
  pose proof (run_callAccept b a bits Code Slot) as Call.
  unfold Step in Arg, Call. cbn [drive]. rewrite Arg. fold a. rewrite Call. reflexivity.
Qed.

Lemma send_Resource b d bits : Loaded (dmem d) b -> Ready d ->
  drive outputExecute 2 (State d (site b 1499879)) bits =
    Some (State (callState (setReg d RDI (site b 11070)) (site b 1499891)) (site b 2633632),bits).
Proof.
  intros Code Slot.
  pose proof (run_formatResource b d bits Code) as Arg.
  set (a := (setReg d RDI (site b 11070))).
  pose proof (run_callResource b a bits Code Slot) as Call.
  unfold Step in Arg, Call. cbn [drive]. rewrite Arg. fold a. rewrite Call. reflexivity.
Qed.

Lemma send_Reject b d bits : Loaded (dmem d) b -> Ready d ->
  drive outputExecute 3 (State d (site b 1499971)) bits =
    Some (State (callState (zeroState (setReg d RDI (site b 4051)) bits) (site b 1499985)) (site b 2633456),skip bits).
Proof.
  intros Code Slot.
  pose proof (run_formatReject b d bits Code) as Arg.
  set (a := (setReg d RDI (site b 4051))).
  pose proof (clear_step b 1499978 1499980 a bits eq_refl
    (at_clearReject _ _ Code)) as Zero.
  pose proof (run_callReject b (zeroState a bits) (skip bits) Code Slot) as Call.
  unfold Step in Arg, Zero, Call. cbn [drive]. rewrite Arg. fold a. rewrite Zero, Call. reflexivity.
Qed.

Lemma send_Decline b d bits : Loaded (dmem d) b -> Ready d ->
  drive outputExecute 3 (State d (site b 1499992)) bits =
    Some (State (callState (zeroState (setReg d RDI (site b 10259)) bits) (site b 1500006)) (site b 2633456),skip bits).
Proof.
  intros Code Slot.
  pose proof (run_formatDecline b d bits Code) as Arg.
  set (a := (setReg d RDI (site b 10259))).
  pose proof (clear_step b 1499999 1500001 a bits eq_refl
    (at_clearDecline _ _ Code)) as Zero.
  pose proof (run_callDecline b (zeroState a bits) (skip bits) Code Slot) as Call.
  unfold Step in Arg, Zero, Call. cbn [drive]. rewrite Arg. fold a. rewrite Zero, Call. reflexivity.
Qed.

Lemma send_Error b d bits : Loaded (dmem d) b -> Ready d ->
  drive outputExecute 3 (State d (site b 1500013)) bits =
    Some (State (callState (zeroState (setReg d RDI (site b 4241)) bits) (site b 1500027)) (site b 2633456),skip bits).
Proof.
  intros Code Slot.
  pose proof (run_formatError b d bits Code) as Arg.
  set (a := (setReg d RDI (site b 4241))).
  pose proof (clear_step b 1500020 1500022 a bits eq_refl
    (at_clearError _ _ Code)) as Zero.
  pose proof (run_callError b (zeroState a bits) (skip bits) Code Slot) as Call.
  unfold Step in Arg, Zero, Call. cbn [drive]. rewrite Arg. fold a. rewrite Zero, Call. reflexivity.
Qed.

End X64OutputCalls.
Print Assumptions X64OutputCalls.send_Accept X64OutputCalls.send_Resource
  X64OutputCalls.send_Reject X64OutputCalls.send_Decline X64OutputCalls.send_Error.
