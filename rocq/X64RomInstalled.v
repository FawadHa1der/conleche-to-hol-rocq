(** Split an installed consecutive byte range without re-assuming
    an image and a placement at each intermediate state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeFrame X64RomNameBytes X64RomBlock X64DriverRomBlock.
Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeFrame X64RomNameBytes X64RomBlock X64DriverRomBlock.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomInstalled.

Definition joined c t := MkBlock (firstPC c) (octets c ++ octets t).
Definition adjacent c t := (firstPC c + List.length (octets c))%nat = firstPC t.

Lemma split_installed c t b d base size sp :
  adjacent c t -> Installed (joined c t) b d base size sp ->
  Installed c b d base size sp /\ Installed t b d base size sp.
Proof.
  intros Adj [Image Place].
  unfold adjacent in Adj.
  unfold BlockImage, joined in Image. cbn [firstPC octets] in Image.
  rewrite List.map_app in Image.
  destruct (bytes_split _ _ _ _ Image) as [Left Right].
  rewrite List.map_length in Right.
  unfold romNameOffset in Right. rewrite offset_add, Adj in Right.
  split; split.
  - exact Left.
  - intros i Range. apply Place. unfold inside, joined in *.
    cbn [firstPC octets]. rewrite List.length_app. lia.
  - exact Right.
  - intros i Range. apply Place. unfold inside, joined in *.
    cbn [firstPC octets]. rewrite List.length_app. lia.
Qed.

End X64RomInstalled.
