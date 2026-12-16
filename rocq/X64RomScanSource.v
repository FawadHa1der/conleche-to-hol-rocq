(** The Scan8 subtree of the generated arm, through the branch that
    checks whether the index reached the end. The next expression,
    the string arena cursor load, is outside this result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap
  AguaLCheckLoadedNanonPush AguaLCheckLoadedReader AguaLCheckLoadedPins
  AguaCheckerInlinedData X64RomParentSteps.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap
  AguaLCheckLoadedNanonPush AguaLCheckLoadedReader X64RomParentSteps.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomScanSource.

Definition generatedScan :=
  match afterParent with
  | Seq _ (Seq (Ite _ (Seq (Seq _ (Seq _ (Ite _ _ (Seq _ (Seq _ arm))))) _) _) _) => arm
  | _ => Skip end.
Definition scanAccepted :=
  match generatedScan with Seq _ (Ite _ _ yes) => yes | _ => Skip end.
Definition scanCommand := Scan8 9 (ArrBytes pinsArray) (Var 6) (Var 12)
  AguaCheckerInlinedData0009.
Definition scanGuard := Compare Ne (Var 9) (Var 12).

Lemma generated_scan_shape :
  generatedScan = Seq scanCommand (Ite scanGuard (Stop (Const (W 0))) scanAccepted).
Proof. reflexivity. Qed.
Lemma scan_pin_prefix : exists rest, AguaCheckerInlinedData0001 =
  [B 1; B 0; B 2; B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 69; B 113; B 1] ++ rest.
Proof. exists (skipn 13 AguaCheckerInlinedData0001). reflexivity. Qed.

Local Opaque generatedScan scanAccepted nanonPushed AguaCheckerInlinedData0001.

Lemma source_scan pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  scanN pins AguaCheckerInlinedData0009 10 12 = 12.
Proof.
  intro Match. destruct scan_pin_prefix as [rest Prefix].
  rewrite Match, Prefix. reflexivity.
Qed.

Local Opaque AguaCheckerInlinedData0009 scanN.

Lemma scan_command input pins extra p k (loc : nat -> word) :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  loc 6%nat = W 10 -> loc 12%nat = W 12 ->
  let s := State (nanonPushed input pins) loc in
  step p k scanCommand s = Ok (Normal,setLoc s 9 (W 12)).
Proof.
  intros Match Start Finish s.
  unfold s, scanCommand. cbn [step evalE bind src8 heap locals].
  rewrite Start, Finish, pushed_bytes.
  assert (Bound : U (W 12) <= Z.of_nat (List.length pins)).
  { rewrite Match, List.length_app, Nat2Z.inj_add, AguaLCheckLoadedPins.pin_rom_size.
    change (U (W 12)) with 12. lia. }
  rewrite (proj2 (Z.leb_le _ _) Bound).
  change (U (W 10)) with 10. change (U (W 12)) with 12.
  rewrite (source_scan pins extra Match). reflexivity.
Qed.

Local Opaque scanCommand.
Definition ScanCorrespondence input pins value :=
  forall p k (loc : nat -> word), loc 6%nat = W 10 -> loc 12%nat = W 12 ->
    let s := State (nanonPushed input pins) loc in
    step p k generatedScan s = step p k scanAccepted (setLoc s 9 value).

Theorem generated_scan input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  ScanCorrespondence input pins (W 12).
Proof.
  intros Match p k loc Start Finish s.
  assert (Guard : evalC scanGuard (setLoc s 9 (W 12)) = Ok false).
  { change (Ok (evalCmp Ne (W 12) (loc 12%nat)) = Ok false).
    rewrite Finish. reflexivity. }
  rewrite generated_scan_shape. cbn [step].
  assert (Scan : step p k scanCommand s = Ok (Normal,setLoc s 9 (W 12))).
  { exact (scan_command input pins extra p k loc Match Start Finish). }
  rewrite Scan. cbn [bind step]. rewrite Guard. reflexivity.
Qed.

End X64RomScanSource.
