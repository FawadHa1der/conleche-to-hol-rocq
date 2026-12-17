(** Locate linked chunk 362 without reducing the million-byte text.
    The lengths of all preceding groups come from the checked link
    segments. Each step retains the actual suffix of the input image. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64LinkedBlocks X64LinkSegments X64CheckerLink AguaLCheckerImage.
From ConLeche Require Import X64CheckerGroup000 X64CheckerSegment000.
From ConLeche Require Import X64CheckerGroup001 X64CheckerSegment001.
From ConLeche Require Import X64CheckerGroup002 X64CheckerSegment002.
From ConLeche Require Import X64CheckerGroup003 X64CheckerSegment003.
From ConLeche Require Import X64CheckerGroup004 X64CheckerSegment004.
From ConLeche Require Import X64CheckerGroup005 X64CheckerSegment005.
From ConLeche Require Import X64CheckerGroup006 X64CheckerSegment006.
From ConLeche Require Import X64CheckerGroup007 X64CheckerSegment007.
From ConLeche Require Import X64CheckerGroup008 X64CheckerSegment008.
From ConLeche Require Import X64CheckerGroup009 X64CheckerSegment009.
From ConLeche Require Import X64CheckerGroup010 X64CheckerSegment010.
From ConLeche Require Import X64CheckerGroup011 X64CheckerSegment011.
From ConLeche Require Import X64CheckerGroup012 X64CheckerSegment012.
From ConLeche Require Import X64CheckerGroup013 X64CheckerSegment013.
From ConLeche Require Import X64CheckerGroup014 X64CheckerSegment014.
From ConLeche Require Import X64CheckerGroup015 X64CheckerSegment015.
From ConLeche Require Import X64CheckerGroup016 X64CheckerSegment016.
From ConLeche Require Import X64CheckerGroup017 X64CheckerSegment017.
From ConLeche Require Import X64CheckerGroup018 X64CheckerSegment018.
From ConLeche Require Import X64CheckerGroup019 X64CheckerSegment019.
From ConLeche Require Import X64CheckerGroup020 X64CheckerSegment020.
From ConLeche Require Import X64CheckerGroup021 X64CheckerSegment021.
From ConLeche Require Import X64CheckerGroup022 X64CheckerSegment022.
From ConLeche Require Import X64CheckerGroup023 X64CheckerSegment023.
From ConLeche Require Import X64CheckerGroup024 X64CheckerSegment024.
From ConLeche Require Import X64CheckerGroup025 X64CheckerSegment025.
From ConLeche Require Import X64CheckerGroup026 X64CheckerSegment026.
From ConLeche Require Import X64CheckerGroup027 X64CheckerSegment027.
From ConLeche Require Import X64CheckerGroup028 X64CheckerSegment028.
From ConLeche Require Import X64CheckerGroup029 X64CheckerSegment029.
From ConLeche Require Import X64CheckerGroup030 X64CheckerSegment030.
From ConLeche Require Import X64CheckerGroup031 X64CheckerSegment031.
From ConLeche Require Import X64CheckerGroup032 X64CheckerSegment032.
From ConLeche Require Import X64CheckerGroup033 X64CheckerSegment033.
From ConLeche Require Import X64CheckerGroup034 X64CheckerSegment034.
From ConLeche Require Import X64CheckerGroup035 X64CheckerSegment035.
From ConLeche Require Import X64CheckerGroup036 X64CheckerSegment036.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64LinkedBlocks X64LinkSegments AguaLCheckerImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomMappedChunk.

Definition At m b pos xs :=
  BytesAt m (W (pos+b)) (imageBytes xs).

Lemma advance {start lo hi xs ds rs} (part : Segment start lo hi xs ds rs)
    {m b ys} :
  At m b lo (xs ++ ys) -> At m b hi ys.
Proof.
  unfold At. rewrite image_app. intro Present.
  pose proof (proj2 (bytes_split _ _ _ _ Present)) as Tail.
  destruct part as [_ Size _ _].
  unfold offset in Tail. rewrite U_W, W_add_mod in Tail.
  replace (lo + b + Z.of_nat (List.length (imageBytes xs))) with (hi+b)
    in Tail by lia.
  exact Tail.
Qed.

Lemma advance_one {start lo hi x ds rs} (part : Segment start lo hi [x] ds rs)
    {m b ys} : At m b lo (x::ys) -> At m b hi ys.
Proof. exact (advance part (m:=m) (b:=b) (ys:=ys)). Qed.

Lemma first m b pos x xs :
  At m b pos (x::xs) -> BytesAt m (W (pos+b)) (blockBytes x).
Proof.
  unfold At. cbn [imageBytes]. intro Present.
  exact (proj1 (bytes_split _ _ _ _ Present)).
Qed.

Local Opaque imageBytes blockBytes.
Theorem chunk_loaded b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2436435+b)) (blockBytes X64CheckerBytes0362.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group035
    (advance group034
    (advance group033
    (advance group032
    (advance group031
    (advance group030
    (advance group029
    (advance group028
    (advance group027
    (advance group026
    (advance group025
    (advance group024
    (advance group023
    (advance group022
    (advance group021
    (advance group020
    (advance group019
    (advance group018
    (advance group017
    (advance group016
    (advance group015
    (advance group014
    (advance group013
    (advance group012
    (advance group011
    (advance group010
    (advance group009
    (advance group008
    (advance group007
    (advance group006
    (advance group005
    (advance group004
    (advance group003
    (advance group002
    (advance group001
    (advance group000 Present)))))))))))))))))))))))))))))))))))) as Group.
  clear Present. rename Group into Present.
  unfold blocks036 in Present. cbn [app] in Present.
  pose proof (advance_one one0360 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0361 Present) as Tail. clear Present. rename Tail into Present.
  exact (first _ _ _ _ _ Present).
Qed.

End X64RomMappedChunk.
Print Assumptions X64RomMappedChunk.chunk_loaded.
