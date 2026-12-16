(** The two dispatch loads and the subsequent pin scan use the prepared
    arrays. Scratch entry, earlier installation steps and the reset may
    change other words. In particular CTL[1] need not remain zero. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLProtectedArray AguaLInstallationCount AguaLInstallRowName AguaLErecCiWrites
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLProtectedArray AguaLInstallRowName AguaLErecCiWrites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinFrame.

Definition safe name := negb (existsb (String.eqb name)
  ["check";"check_a";"intern_reserved_pins";"rom_names_to"]).

Lemma checked : arrayProgramSafeb 128 safe AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Definition Frame base m :=
  words m (tier0 67) = words base (tier0 67) /\
  words m (tier0 128) = words base (tier0 128).

Local Opaque AguaCheckerSourceProgram exec invoke W U add mul.

Lemma preserve name k args s values t base :
  AguaLInstallationCount.allowed name = true -> safe name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Frame base (heap s) -> Frame base (heap t).
Proof.
  intros Rows Pins Run [R P]. split.
  - rewrite <- R.
    exact (call_array_preserved 67 AguaLInstallationCount.allowed AguaCheckerSourceProgram k
      name args s values t (array_program_closed _ _ _ AguaLInstallationCount.array_safe)
      Rows Run (tier0 67) eq_refl).
  - rewrite <- P.
    exact (call_array_preserved 128 safe AguaCheckerSourceProgram k
      name args s values t (array_program_closed _ _ _ checked)
      Pins Run (tier0 128) eq_refl).
Qed.

Lemma field base m address value :
  Frame base m ->
  ld64 m (tier0 67) address = Ok value ->
  value = readWord base (tier0 67) address.
Proof.
  intros [Rows _] Read. unfold ld64 in Read. rewrite Rows in Read.
  unfold readWord, getD.
  destruct (getZ (words base (tier0 67)) (U address)) as [w|]; [|discriminate].
  injection Read as Equal. exact (eq_sym Equal).
Qed.

Lemma entry base index reset values tag raw :
  Frame base (heap reset) ->
  ld64 (heap reset) (tier0 67) (add (W 1) (mul (W 8) index)) = Ok tag ->
  ld64 (heap reset) (tier0 67) (add (W 2) (mul (W 8) index)) = Ok raw ->
  let s := setLoc (setLoc (setLocs reset [6%nat] values) 2 tag)
    3 (evalBin BAnd raw (W 4294967295)) in
  words (heap s) (tier0 128) = words base (tier0 128) /\
  locals s 2%nat = declWord base index 1 /\
  locals s 3%nat = installName base index.
Proof.
  intros Kept T N s.
  pose proof (field _ _ _ _ Kept T) as Tag.
  pose proof (field _ _ _ _ Kept N) as Name.
  split; [exact (proj2 Kept)|]. split; [exact Tag|].
  unfold s. rewrite Name. reflexivity.
Qed.
End AguaLPendingPinFrame.
Print Assumptions AguaLPendingPinFrame.checked AguaLPendingPinFrame.preserve
  AguaLPendingPinFrame.entry.
