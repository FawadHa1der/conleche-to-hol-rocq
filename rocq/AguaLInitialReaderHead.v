(** Continue the generated reader immediately after its recursive child.
    Check both byte spans in the actual pin array. Its length fits in an
    unsigned word at the driver boundary. The two-byte payload is scanned
    and copied before advancing the arena cursor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiInitialHeap
  AguaLCheckLoadedPresize AguaLCheckLoadedPins AguaLCheckLoadedReader
  AguaLCheckLoadedNanonPush AguaCheckerInlinedData X64InternalNstr
  X64RomParentSteps X64RomWordLoad X64RomScanSource X64RomArenaSource
  X64RomCopyPrepSource X64RomCommitSource.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiInitialHeap
  AguaLCheckLoadedPresize AguaLCheckLoadedReader AguaLCheckLoadedNanonPush
  X64InternalNstr X64RomParentSteps X64RomWordLoad X64RomScanSource X64RomArenaSource
  X64RomCopyPrepSource X64RomCommitSource.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInitialReaderHead.

Definition spanEnd amount := Binary BAdd (Var 6) amount.
Definition rejected amount :=
  COr (Compare Ult (Len8 pinsArray) (spanEnd amount))
    (Compare Ult (spanEnd amount) (Var 6)).
Definition stop := Stop (Const (W 0)).
Definition readSize := Seq Skip
  (Seq (Assign 7 (Ld8x8 (ArrBytes pinsArray) (Var 6))) (Seq (Assign 4 (Var 7)) Skip)).
Definition header := Seq Skip (Seq (Seq (Assign 6 (Var 3)) Skip)
  (Ite (rejected (Const (W 8))) stop readSize)).
Definition copySpan := Seq Skip (Seq
  (Seq (Assign 6 (Binary BAdd (Var 3) (Const (W 8)))) (Seq (Assign 7 (Var 4)) Skip))
  (Ite (rejected (Var 7)) stop (Seq Skip (Seq (Assign 12 (spanEnd (Var 7))) generatedScan)))).
Definition numericTail :=
  match afterParent with Seq _ (Seq _ tail) => tail | _ => Skip end.
Definition isString := Compare Eq (Var 1) (Const (W 1)).
Lemma parent_shape :
  afterParent = Seq header (Seq (Ite isString (Seq copySpan stringArm) Skip) numericTail).
Proof. reflexivity. Qed.

Definition fromChild input pins :=
  setLocs (State (nanonPushed input pins) (locals (tagged (presized input pins) (W 0) (W 1))))
    [2%nat;3%nat] [W 0;W 2].
Definition headerAt input pins := setLoc (fromChild input pins) 6 (W 2).
Definition sized input pins := setLoc (setLoc (headerAt input pins) 7 (W 2)) 4 (W 2).
Definition checkedAt input pins := setLoc (setLoc (sized input pins) 6 (W 10)) 7 (W 2).
Definition scanAt input pins := setLoc (checkedAt input pins) 12 (W 12).
Definition arenaAt input pins := setLoc (scanAt input pins) 9 (W 12).
Definition copyAt input pins := arenaLocals (arenaAt input pins) (W 0) (W 0) (W 0).
Definition beforeIntern input pins := advancedLocals input pins (locals (copyAt input pins)).

Local Opaque AguaCheckerInlinedData0001 presized nanonPushed advancedHeap
  generatedScan scanAccepted arenaTail afterCopy copiedEq.

Lemma pin_length input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Z.of_nat (List.length pins) < wordModulus ->
  12 <= U (len8 (nanonPushed input pins) pinsArray).
Proof.
  intros Match Fits. unfold len8. rewrite pushed_bytes, U_W, Z.mod_small by lia.
  rewrite Match, List.length_app, Nat2Z.inj_add, AguaLCheckLoadedPins.pin_rom_size. lia.
Qed.

Lemma safe_header input pins :
  12 <= U (len8 (nanonPushed input pins) pinsArray) ->
  evalC (rejected (Const (W 8))) (headerAt input pins) = Ok false.
Proof.
  intro Size.
  change ((if U (len8 (nanonPushed input pins) pinsArray) <? 10
           then Ok true else Ok false) = Ok false).
  assert (Bound : 10 <= U (len8 (nanonPushed input pins) pinsArray)) by lia.
  rewrite (proj2 (Z.ltb_ge _ _) Bound).
  reflexivity.
Qed.
Lemma safe_copy input pins :
  12 <= U (len8 (nanonPushed input pins) pinsArray) ->
  evalC (rejected (Var 7)) (checkedAt input pins) = Ok false.
Proof.
  intro Size.
  change ((if U (len8 (nanonPushed input pins) pinsArray) <? 12
           then Ok true else Ok false) = Ok false).
  rewrite (proj2 (Z.ltb_ge _ _) Size). reflexivity.
Qed.

Local Opaque ld8x8.
Lemma load_header p k s :
  ld8x8 (heap s) (ArrBytes pinsArray) (locals s 6) = Ok (W 2) ->
  step p k readSize s = Ok (Normal,setLoc (setLoc s 7 (W 2)) 4 (W 2)).
Proof. intro Load. unfold readSize. cbn [step evalE bind]. rewrite Load. reflexivity. Qed.

Local Opaque readSize.
Lemma read_header input pins extra p k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  12 <= U (len8 (nanonPushed input pins) pinsArray) ->
  step p k header (fromChild input pins) = Ok (Normal,sized input pins).
Proof.
  intros Match Size.
  change (step p k (Ite (rejected (Const (W 8))) stop readSize) (headerAt input pins) =
    Ok (Normal,sized input pins)).
  cbn [step]. rewrite (safe_header input pins Size).
  exact (load_header p k (headerAt input pins) (source_word input pins extra Match)).
Qed.

Lemma scan_to_commit input pins extra p k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  step p k generatedScan (scanAt input pins) = Ok (Normal,beforeIntern input pins) /\
  evalArgs stringArgs (beforeIntern input pins) = Ok nstrArgs.
Proof.
  intro Match.
  assert (Scan : step p k generatedScan (scanAt input pins) =
    step p k scanAccepted (arenaAt input pins)).
  { exact (generated_scan input pins extra Match p k (locals (scanAt input pins)) eq_refl eq_refl). }
  assert (Arena : step p k scanAccepted (arenaAt input pins) =
    step p k arenaTail (copyAt input pins)).
  { exact (generated_arena input pins p k (locals (arenaAt input pins)) eq_refl). }
  pose (loc := locals (copyAt input pins)).
  assert (Copy : step p k arenaTail (copyAt input pins) =
    step p k afterCopy (State (copiedEq input pins) loc)).
  { exact (generated_copy input pins extra Match p k loc eq_refl eq_refl eq_refl eq_refl). }
  rewrite Scan, Arena, Copy.
  exact (generated_commit input pins p k loc eq_refl eq_refl eq_refl eq_refl).
Qed.

Lemma prepare_intern input pins extra p k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  12 <= U (len8 (nanonPushed input pins) pinsArray) ->
  step p k copySpan (sized input pins) = Ok (Normal,beforeIntern input pins) /\
  evalArgs stringArgs (beforeIntern input pins) = Ok nstrArgs.
Proof.
  intros Match Size.
  change (step p k (Ite (rejected (Var 7)) stop
      (Seq Skip (Seq (Assign 12 (spanEnd (Var 7))) generatedScan))) (checkedAt input pins) =
    Ok (Normal,beforeIntern input pins) /\
    evalArgs stringArgs (beforeIntern input pins) = Ok nstrArgs).
  cbn [step]. rewrite (safe_copy input pins Size).
  exact (scan_to_commit input pins extra p k Match).
Qed.

End AguaLInitialReaderHead.
