(** Three disjoint slices of main. Both CALL instructions have their
    own PC-relative destination. The sequential CALL is mainCall. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ELFMainCall
  X64ELFMapping X64OutputFrame X64OutputSteps.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ELFMainCall
  X64ELFMapping X64OutputFrame X64OutputSteps.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CallerBytes.

Definition readMode := [B 76; B 139; B 108; B 36; B 32].
Definition leaPins := [B 72; B 141; B 21; B 109; B 81; B 233; B 255].
Definition pinsLength := [B 185; B 116; B 0; B 22; B 0].
Definition cmpMode := [B 65; B 131; B 253; B 2].
Definition jlSingle := [B 15; B 140; B 131; B 0; B 0; B 0].
Definition copyInput := [B 76; B 137; B 255].
Definition copyLength := [B 76; B 137; B 246].
Definition readBase := [B 76; B 139; B 4; B 36].
Definition readLength := [B 76; B 139; B 76; B 36; B 8].
Definition readBase12 := [B 76; B 139; B 36; B 36].
Definition copyBase12 := [B 77; B 137; B 224].
Definition readLengthBX := [B 72; B 139; B 92; B 36; B 8].
Definition copyLengthBX := [B 73; B 137; B 217].
Definition phaseACall := [B 232; B 16; B 6; B 0; B 0].

Definition selectText := readMode ++ leaPins ++ pinsLength ++ cmpMode ++ jlSingle.
Definition serialText := copyInput ++ copyLength ++ readBase ++ readLength.
Definition phaseAText := copyInput ++ copyLength ++ readBase12 ++ copyBase12 ++
  readLengthBX ++ copyLengthBX ++ phaseACall.

Definition SelectAt m b := BytesAt m (site b 1498871) selectText.
Definition SerialAt m b := BytesAt m (site b 1499029) serialText.
Definition PhaseAAt m b := BytesAt m (site b 1498898) phaseAText.

Lemma select_size : Z.of_nat (List.length selectText) = 27.
Proof. reflexivity. Qed.
Lemma serial_size : Z.of_nat (List.length serialText) = 15.
Proof. reflexivity. Qed.
Lemma phase_a_size : Z.of_nat (List.length phaseAText) = 26.
Proof. reflexivity. Qed.

Local Opaque selectText serialText phaseAText.
Lemma select_loaded f b m :
  ImageAt f b m -> FileAt f 1494775 selectText -> SelectAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498871 1494775 selectText Image Code _).
  intros i Bound. pose proof select_size. unfold Offsets. lia.
Qed.

Lemma serial_loaded f b m :
  ImageAt f b m -> FileAt f 1494933 serialText -> SerialAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1499029 1494933 serialText Image Code _).
  intros i Bound. pose proof serial_size. unfold Offsets. lia.
Qed.

Lemma phase_a_loaded f b m :
  ImageAt f b m -> FileAt f 1494802 phaseAText -> PhaseAAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498898 1494802 phaseAText Image Code _).
  intros i Bound. pose proof phase_a_size. unfold Offsets. lia.
Qed.

End X64CallerBytes.
Print Assumptions X64CallerBytes.select_loaded X64CallerBytes.phase_a_loaded.
