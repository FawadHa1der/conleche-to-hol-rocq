(** Current-memory trace of the shared region mmap setup, including
    the pinned constant load and the store to the second local word. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64MainLoop X64MainLoopEntry
  X64MainMapDecode X64MainCloseDecode AguaLELFCallerStack.
Import ListNotations X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64MainLoop X64MainLoopEntry
  X64MainMapDecode X64MainCloseDecode.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainRegionSetup.

Definition leaSize := [B 72; B 141; B 5; B 110; B 235; B 255; B 255].
Definition getSize := [B 72; B 139; B 48].
Definition noHint := [B 49; B 255].
Definition spillSize := [B 72; B 137; B 116; B 36; B 8].
Definition readWrite := [B 186; B 3; B 0; B 0; B 0].
Definition anonPrivate := [B 185; B 34; B 64; B 0; B 0].
Definition noFile := [B 65; B 184; B 255; B 255; B 255; B 255].
Definition zeroOffset := [B 69; B 49; B 201].
Definition regionDisp := [B 14; B 80; B 17; B 0].
Definition setupText := leaSize ++ getSize ++ noHint ++ spillSize ++ readWrite ++
  anonPrivate ++ noFile ++ zeroOffset ++ (B 232 :: regionDisp).
Definition SetupAt m b := BytesAt m (site b 1498697) setupText.
Definition SetupFile f := FileAt f 1494601 setupText /\
  FileAt f 1493438 (AguaLELFCallerStack.savedWord (W regionSize)).

Lemma setup_loaded f b m :
  ImageAt f b m -> SetupFile f -> SetupAt m b /\
    load 8 m (site b 1493438) = Some (U (W regionSize)).
Proof.
  intros Image [Code Constant]. split.
  - refine (to_bytes f b m 1498697 1494601 setupText Image Code _).
    intros i Bound. change (i < 41)%nat in Bound. unfold Offsets. lia.
  - exact (loaded_constant f b m 1493438 _ Image ltac:(lia) ltac:(lia) Constant).
Qed.

Definition firstArgs b d (bits : Bits) :=
  narrowResult (setReg (setReg d RAX (site b 1493438)) RSI (W regionSize))
    RDI 0 (bits 0%nat).
Definition sizeWord d := offset (regs d RSP) 8.
Definition staged b d bits := setMem (firstArgs b d bits)
  (store 8 (dmem d) (sizeWord d) (U (W regionSize))).
Definition regionArgs d (bits : Bits) :=
  let a := setReg d RDX (W 3) in let k := setReg a RCX (W 16418) in
  narrowResult (setReg k R8 (W 4294967295)) R9 0 (bits 0%nat).
Definition regionCall b d bits := callState (regionArgs d bits) (site b 1498738).

Local Opaque W U load store closeExecute mapExecute.

Lemma spill_step b d bits :
  (exists x, load 8 (dmem d) (sizeWord d) = Some x) ->
  BytesAt (dmem d) (site b 1498709) spillSize ->
  Step b 1498709 (firstArgs b d bits) (skip bits) 1498714 (staged b d bits) (skip bits).
Proof.
  intros [x Room] Code.
  refine (regular_step b 1498709 1498714 (firstArgs b d bits) (skip bits) spillSize
    (Mov64 (Mem (Addr RSP None 8)) (RM (Reg RSI))) 5 _ _ _ eq_refl _ _ Code).
  - cbn [spillSize List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. unfold writeMem.
    assert (At : addr (firstArgs b d bits) (Addr RSP None 8) = sizeWord d).
    { unfold addr, sizeWord, offset. cbn [base displacement index]. rewrite Z.add_0_r. reflexivity. }
    rewrite At. change (dmem (firstArgs b d bits)) with (dmem d). rewrite Room. reflexivity.
Qed.

Lemma setup_run b d bits :
  SetupAt (dmem d) b -> load 8 (dmem d) (site b 1493438) = Some (U (W regionSize)) ->
  (exists x, load 8 (dmem d) (sizeWord d) = Some x) ->
  drive closeExecute 4 (State d (site b 1498697)) bits =
    Some (State (staged b d bits) (site b 1498714),skip bits).
Proof.
  intros Code Size Room.
  set (p := setReg d RAX (site b 1493438)).
  set (n := setReg p RSI (W regionSize)).
  pose proof (lea_step b 1498697 1498704 d bits leaSize RAX (-5266) 1493438
    ltac:(cbn [leaSize List.length]; lia) eq_refl eq_refl
    ltac:(intro; reflexivity) ltac:(intro; reflexivity)
    (subbytes _ b 1498697 setupText 0 leaSize eq_refl Code)) as Ptr.
  pose proof (read_constant b 1498704 1498707 p bits getSize RAX RSI (W regionSize)
    ltac:(cbn [getSize List.length]; lia) eq_refl ltac:(intro; reflexivity)
    Size (subbytes _ b 1498697 setupText 7 getSize eq_refl Code)) as Read.
  pose proof (extra_step b 1498707 1498709 n bits noHint (Zero32 RDI) 2
    (firstArgs b d bits) (skip bits) ltac:(cbn [noHint List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498697 setupText 10 noHint eq_refl Code)) as Clear.
  pose proof (spill_step b d bits Room
    (subbytes _ b 1498697 setupText 12 spillSize eq_refl Code)) as Write.
  refine (follow _ _ _ _ _ _ _ 3 _ _ (known _ _ _ _ _ _ _ Ptr) _).
  refine (follow _ _ _ _ _ _ _ 2 _ _ (known _ _ _ _ _ _ _ Read) _).
  refine (follow _ _ _ _ _ _ _ 1 _ _ (known _ _ _ _ _ _ _ Clear) _).
  exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Write) eq_refl).
Qed.

Lemma request_run b d bits :
  SetupAt (dmem d) b -> Ready d ->
  drive closeExecute 5 (State d (site b 1498714)) bits =
    Some (State (regionCall b d bits) (site b 2633344),skip bits).
Proof.
  intros Code Free.
  set (a := setReg d RDX (W 3)).
  set (k := setReg a RCX (W 16418)).
  set (u := setReg k R8 (W 4294967295)).
  pose proof (extra_step b 1498714 1498719 d bits readWrite (Imm32 RDX 3) 5 a bits
    ltac:(cbn [readWrite List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498697 setupText 17 readWrite eq_refl Code)) as Prot.
  pose proof (extra_step b 1498719 1498724 a bits anonPrivate (Imm32 RCX 16418) 5 k bits
    ltac:(cbn [anonPrivate List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498697 setupText 22 anonPrivate eq_refl Code)) as FlagsStep.
  pose proof (close_step b 1498724 1498730 k bits noFile (UpperImm R8 4294967295) 6 u bits
    ltac:(cbn [noFile List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498697 setupText 27 noFile eq_refl Code)) as Desc.
  pose proof (scalar_step b 1498730 1498733 u bits zeroOffset (ScalarExtra (Zero32 R9)) 3
    (regionArgs d bits) (skip bits) ltac:(cbn [zeroOffset List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498697 setupText 33 zeroOffset eq_refl Code)) as Offset.
  pose proof (direct_call b 1498733 1498738 2633344 1134606 (regionArgs d bits)
    (skip bits) regionDisp eq_refl eq_refl eq_refl eq_refl Free
    (subbytes _ b 1498697 setupText 36 (B 232 :: regionDisp) eq_refl Code)) as Call.
  assert (Extra : Hit b 1498730 u bits 1498733 (regionArgs d bits) (skip bits)).
  { apply lift_map_step. exact Offset. }
  refine (follow _ _ _ _ _ _ _ 4 _ _ (known _ _ _ _ _ _ _ Prot) _).
  refine (follow _ _ _ _ _ _ _ 3 _ _ (known _ _ _ _ _ _ _ FlagsStep) _).
  refine (follow _ _ _ _ _ _ _ 2 _ _ Desc _).
  refine (follow _ _ _ _ _ _ _ 1 _ _ Extra _).
  exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Call) eq_refl).
Qed.

End X64MainRegionSetup.
Print Assumptions X64MainRegionSetup.setup_run X64MainRegionSetup.request_run.
