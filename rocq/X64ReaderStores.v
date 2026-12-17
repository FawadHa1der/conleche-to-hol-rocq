(** The 5,361 setup stores begin 2,920 bytes into block 43 and
    their 18-byte tail ends inside block 65. Only these blocks enter
    the executable byte comparison. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64SetupStoreSequence X64CheckerStoreImage X64SetupGuardBytes X64SetupTailBytes
  X64CheckModeBytes X64CapELF X64LinkedBlocks X64LinkSegments X64CheckerLink
  X64RomMappedChunk AguaLCheckerImage.
From ConLeche Require Import X64CheckerGroup000 X64CheckerSegment000.
From ConLeche Require Import X64CheckerGroup001 X64CheckerSegment001.
From ConLeche Require Import X64CheckerGroup002 X64CheckerSegment002.
From ConLeche Require Import X64CheckerGroup003 X64CheckerSegment003.
From ConLeche Require Import X64CheckerGroup004 X64CheckerSegment004.
From ConLeche Require Import X64CheckerGroup005 X64CheckerSegment005.
From ConLeche Require Import X64CheckerGroup006 X64CheckerSegment006.
From ConLeche Require Import X64CheckerGroup007.
From ConLeche Require Import X64CheckerGroup008.
From ConLeche Require Import X64CheckerGroup009.
From ConLeche Require Import X64CheckerGroup010.
From ConLeche Require Import X64CheckerGroup011.
From ConLeche Require Import X64CheckerGroup012.
From ConLeche Require Import X64CheckerGroup013.
From ConLeche Require Import X64CheckerGroup014.
From ConLeche Require Import X64CheckerGroup015.
From ConLeche Require Import X64CheckerGroup016.
From ConLeche Require Import X64CheckerGroup017.
From ConLeche Require Import X64CheckerGroup018.
From ConLeche Require Import X64CheckerGroup019.
From ConLeche Require Import X64CheckerGroup020.
From ConLeche Require Import X64CheckerGroup021.
From ConLeche Require Import X64CheckerGroup022.
From ConLeche Require Import X64CheckerGroup023.
From ConLeche Require Import X64CheckerGroup024.
From ConLeche Require Import X64CheckerGroup025.
From ConLeche Require Import X64CheckerGroup026.
From ConLeche Require Import X64CheckerGroup027.
From ConLeche Require Import X64CheckerGroup028.
From ConLeche Require Import X64CheckerGroup029.
From ConLeche Require Import X64CheckerGroup030.
From ConLeche Require Import X64CheckerGroup031.
From ConLeche Require Import X64CheckerGroup032.
From ConLeche Require Import X64CheckerGroup033.
From ConLeche Require Import X64CheckerGroup034.
From ConLeche Require Import X64CheckerGroup035.
From ConLeche Require Import X64CheckerGroup036.
From ConLeche Require Import X64CheckerGroup037.
From ConLeche Require Import X64CheckerGroup038.
From ConLeche Require Import X64CheckerGroup039.
From ConLeche Require Import X64CheckerGroup040.
From ConLeche Require Import X64CheckerGroup041.
From ConLeche Require Import X64CheckerGroup042.
From ConLeche Require Import X64CheckerGroup043.
From ConLeche Require Import X64CheckerGroup044.
From ConLeche Require Import X64CheckerGroup045.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64SetupStoreSequence X64CheckerStoreImage X64SetupGuardBytes X64SetupTailBytes
  X64CheckModeBytes X64CapELF X64LinkedBlocks X64LinkSegments
  X64RomMappedChunk AguaLCheckerImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderStores.

Definition storeBlocks := [
  X64CheckerBytes0043.linkedBlock;
  X64CheckerBytes0044.linkedBlock;
  X64CheckerBytes0045.linkedBlock;
  X64CheckerBytes0046.linkedBlock;
  X64CheckerBytes0047.linkedBlock;
  X64CheckerBytes0048.linkedBlock;
  X64CheckerBytes0049.linkedBlock;
  X64CheckerBytes0050.linkedBlock;
  X64CheckerBytes0051.linkedBlock;
  X64CheckerBytes0052.linkedBlock;
  X64CheckerBytes0053.linkedBlock;
  X64CheckerBytes0054.linkedBlock;
  X64CheckerBytes0055.linkedBlock;
  X64CheckerBytes0056.linkedBlock;
  X64CheckerBytes0057.linkedBlock;
  X64CheckerBytes0058.linkedBlock;
  X64CheckerBytes0059.linkedBlock;
  X64CheckerBytes0060.linkedBlock;
  X64CheckerBytes0061.linkedBlock;
  X64CheckerBytes0062.linkedBlock;
  X64CheckerBytes0063.linkedBlock;
  X64CheckerBytes0064.linkedBlock;
  X64CheckerBytes0065.linkedBlock
].

Local Lemma prefix_at m b pos xs ys :
  At m b pos (xs ++ ys) -> BytesAt m (W (pos+b)) (imageBytes xs).
Proof.
  unfold At. rewrite image_app. intro Present.
  exact (proj1 (bytes_split _ _ _ _ Present)).
Qed.

Local Opaque imageBytes blockBytes.
Local Lemma loaded_blocks b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (1672617+b)) (imageBytes storeBlocks).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))) as More.
  clear Present. rename More into Present.
  unfold blocks004 in Present. cbn [app] in Present.
  pose proof (advance_one one0040 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0041 Present) as More. clear Present. rename More into Present.
  pose proof (advance_one one0042 Present) as More. clear Present. rename More into Present.
  exact (prefix_at m b 1672617 storeBlocks
    ([
      X64CheckerBytes0066.linkedBlock;
      X64CheckerBytes0067.linkedBlock;
      X64CheckerBytes0068.linkedBlock;
      X64CheckerBytes0069.linkedBlock
    ] ++
    blocks007 ++
    blocks008 ++
    blocks009 ++
    blocks010 ++
    blocks011 ++
    blocks012 ++
    blocks013 ++
    blocks014 ++
    blocks015 ++
    blocks016 ++
    blocks017 ++
    blocks018 ++
    blocks019 ++
    blocks020 ++
    blocks021 ++
    blocks022 ++
    blocks023 ++
    blocks024 ++
    blocks025 ++
    blocks026 ++
    blocks027 ++
    blocks028 ++
    blocks029 ++
    blocks030 ++
    blocks031 ++
    blocks032 ++
    blocks033 ++
    blocks034 ++
    blocks035 ++
    blocks036 ++
    blocks037 ++
    blocks038 ++
    blocks039 ++
    blocks040 ++
    blocks041 ++
    blocks042 ++
    blocks043 ++
    blocks044 ++
    blocks045) Present).
Qed.

Local Lemma bytes_agree xs ys :
  sameOctets (map UB xs) (map UB ys) = true -> xs = ys.
Proof.
  intro Test. pose proof (same_octets_sound _ _ Test) as Equal.
  apply (f_equal (map B)) in Equal. now rewrite !octets_roundtrip in Equal.
Qed.

Definition setup := sequenceBytes checkerGroups ++ tailBytes.

Local Transparent imageBytes blockBytes.
Lemma setup_window :
  firstn (List.length setup) (skipn 2920 (imageBytes storeBlocks)) = setup.
Proof.
  change (firstn (List.length setup) (skipn 2920 (List.concat [
    List.concat X64CheckerBytes0043.rows;
    List.concat X64CheckerBytes0044.rows;
    List.concat X64CheckerBytes0045.rows;
    List.concat X64CheckerBytes0046.rows;
    List.concat X64CheckerBytes0047.rows;
    List.concat X64CheckerBytes0048.rows;
    List.concat X64CheckerBytes0049.rows;
    List.concat X64CheckerBytes0050.rows;
    List.concat X64CheckerBytes0051.rows;
    List.concat X64CheckerBytes0052.rows;
    List.concat X64CheckerBytes0053.rows;
    List.concat X64CheckerBytes0054.rows;
    List.concat X64CheckerBytes0055.rows;
    List.concat X64CheckerBytes0056.rows;
    List.concat X64CheckerBytes0057.rows;
    List.concat X64CheckerBytes0058.rows;
    List.concat X64CheckerBytes0059.rows;
    List.concat X64CheckerBytes0060.rows;
    List.concat X64CheckerBytes0061.rows;
    List.concat X64CheckerBytes0062.rows;
    List.concat X64CheckerBytes0063.rows;
    List.concat X64CheckerBytes0064.rows;
    List.concat X64CheckerBytes0065.rows
  ])) = setup).
  apply bytes_agree. vm_compute. reflexivity.
Qed.

Local Opaque imageBytes blockBytes checkerGroups sequenceBytes.
Theorem store_image b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (guardPC b 39) (sequenceBytes checkerGroups ++ tailBytes).
Proof.
  intro Whole.
  pose proof (subpiece_loaded _ _ _ 2920 (List.length setup) (loaded_blocks b m Whole))
    as Window.
  assert (Start : offset (W (1672617+b)) 2920 = guardPC b 39).
  { rewrite guard_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (1672617+b+2920 = b+1675498+39). lia. }
  rewrite Start, setup_window in Window. exact Window.
Qed.
End X64ReaderStores.
