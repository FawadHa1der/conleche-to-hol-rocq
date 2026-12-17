(** Extract the entry bytes from the same rebased, loaded checker image.
    Use sizes from the link proofs up to the one small block containing
    the callee. No independent guard-image premise is needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckModeBytes X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerLink
  X64RomMappedChunk X64InternalImage X64RomStringCallBytes X64NstrGuardBytes
  AguaLCheckerImage.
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
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckModeBytes X64CodeOverlay X64TextImage X64LinkedBlocks
  X64RomMappedChunk X64InternalImage X64RomStringCallBytes X64NstrGuardBytes
  AguaLCheckerImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64NstrGuardImage.

Lemma guard_piece :
  firstn 26 (skipn 1227 (blockBytes X64CheckerBytes0222.linkedBlock)) = guardBytes.
Proof.
  change (firstn 26 (skipn 1227 (List.concat X64CheckerBytes0222.rows)) = guardBytes).
  vm_compute. reflexivity.
Qed.

Local Opaque blockBytes imageBytes.
Lemma nstr_chunk b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2122216+b)) (blockBytes X64CheckerBytes0222.linkedBlock).
Proof.
  intro Present. change (At m b 1500476 checkerBlocks) in Present.
  unfold checkerBlocks in Present.
  pose proof (advance group021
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
    (advance group000 Present)))))))))))))))))))))) as Group.
  clear Present. rename Group into Present.
  unfold blocks022 in Present. cbn [app] in Present.
  pose proof (advance_one one0220 Present) as Tail. clear Present. rename Tail into Present.
  pose proof (advance_one one0221 Present) as Tail. clear Present. rename Tail into Present.
  exact (first _ _ _ _ _ Present).
Qed.

Local Opaque checkerText.
Theorem loaded_guard b m :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) m ->
  BytesAt m (nstrPC b) guardBytes.
Proof.
  intros Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 1227 26 (nstr_chunk b m Text)) as Piece.
  assert (AtGuard : offset (W (2122216+b)) 1227 = nstrPC b).
  { unfold offset, nstrPC. rewrite U_W, W_add_mod. f_equal.
    change (2122216 + b + 1227 = b + 2123443). lia. }
  rewrite AtGuard, guard_piece in Piece. exact Piece.
Qed.
End X64NstrGuardImage.
Print Assumptions X64NstrGuardImage.guard_piece.
Print Assumptions X64NstrGuardImage.loaded_guard.
