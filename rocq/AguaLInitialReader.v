(** Complete source evaluation of the initial rom_name call on the
    presized heap. The length and prefix premises are driver inputs,
    and the four-step depth threshold is checked in both directions. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProgramRun AguaLCheckModeProgram
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames
  AguaLCheckLoadedReader AguaLCheckLoadedChild AguaLCheckLoadedNanon
  AguaLCheckLoadedNanonFind AguaLCheckLoadedNanonPush AguaLArenaNullaryInternCode
  AguaLRomNameCode AguaLRomPairSource AguaCheckerInlinedProgram AguaCheckerInlinedData
  X64InternalNstr X64RomCommitSource X64NstrPush
  AguaLInitialReaderIntern AguaLInitialReaderHead.
Import ListNotations X64Words AguaL AguaLProgramRun AguaLCheckModeProgram
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames
  AguaLCheckLoadedReader AguaLCheckLoadedChild AguaLCheckLoadedNanon
  AguaLCheckLoadedNanonFind AguaLCheckLoadedNanonPush AguaLArenaNullaryInternCode
  AguaLRomNameCode AguaLRomPairSource X64InternalNstr X64RomCommitSource X64NstrPush
  AguaLInitialReaderIntern AguaLInitialReaderHead.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInitialReader.

Lemma string_done : stringTail = romNameStringDone.
Proof. reflexivity. Qed.

Definition returned input pins :=
  setLoc (State (nstrPushed input pins) (locals (beforeIntern input pins))) 2 (W 67108864).

Local Opaque AguaCheckerInlinedProgram AguaCheckerInlinedData0001 presized
  nanonPushed nstrPushed advancedHeap afterParent stringTail stringArm.

Lemma intern_return input pins k :
  evalArgs stringArgs (beforeIntern input pins) = Ok nstrArgs ->
  let n := Datatypes.S (Datatypes.S (Datatypes.S k)) in
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram n)
    stringArm (beforeIntern input pins) =
    Ok (Returned [W 67108864; W 12], returned input pins).
Proof.
  intros Args n. rewrite generated_string_shape.
  rewrite (call_resume AguaCheckerInlinedProgram n [2%nat] "intern_nstr"
    stringArgs stringTail (beforeIntern input pins) nstrArgs Args).
  change (heap (beforeIntern input pins)) with (advancedHeap input pins).
  unfold n. rewrite intern_inlined, string_done. reflexivity.
Qed.

Lemma string_tag input pins : evalC isString (sized input pins) = Ok true.
Proof. reflexivity. Qed.
Local Opaque header copySpan numericTail isString.
Lemma continue_parent input pins extra k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Z.of_nat (List.length pins) < wordModulus ->
  let n := Datatypes.S (Datatypes.S (Datatypes.S k)) in
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram n)
    afterParent (fromChild input pins) =
    Ok (Returned [W 67108864; W 12], returned input pins).
Proof.
  intros Match Fits n.
  pose proof (pin_length input pins extra Match Fits) as Size.
  pose (p := AguaCheckerInlinedProgram). pose (f := exec p n).
  pose proof (read_header input pins extra p f Match Size) as Header.
  destruct (prepare_intern input pins extra p f Match Size) as [Copy Args].
  assert (Arm : step p f stringArm (beforeIntern input pins) =
    Ok (Returned [W 67108864; W 12], returned input pins)).
  { exact (intern_return input pins k Args). }
  pose proof (string_tag input pins) as Tag.
  change (step p f afterParent (fromChild input pins) =
    Ok (Returned [W 67108864; W 12], returned input pins)).
  rewrite parent_shape. cbn [step]. rewrite Header. cbn [bind step].
  rewrite Tag. cbn [bind step]. rewrite Copy. cbn [bind]. rewrite Arm. reflexivity.
Qed.

Theorem read_initial input pins extra k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Z.of_nat (List.length pins) < wordModulus ->
  oneName (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))) (W 0)
    (presized input pins) = readerResult (nstrPushed input pins).
Proof.
  intros Match Fits.
  rewrite one_name_step, (proj1 (first_two_tags input pins extra Match)).
  cbn [bind]. unfold readBranch.
  pose (n := Datatypes.S (Datatypes.S (Datatypes.S k))).
  change (bodyResult (resume AguaCheckerInlinedProgram n [2%nat;3%nat]
    afterParent (tagged (presized input pins) (W 0) (W 1))
    (oneName n (W 1) (presized input pins))) = readerResult (nstrPushed input pins)).
  unfold n. rewrite (child_inlined input pins extra k Match).
  exact (f_equal bodyResult (continue_parent input pins extra k Match Fits)).
Qed.

Lemma zero_reader a m : oneName 0 a m = Error OutOfFuel.
Proof. unfold oneName. rewrite (@run_lookup _ _ _ _ _ _ reader_lookup). reflexivity. Qed.

Lemma anon_zero m :
  run AguaCheckerInlinedProgram 0 "intern_nanon" [] m = Error OutOfFuel.
Proof. rewrite (@run_lookup _ _ _ _ _ _ inlined_nanon_lookup). reflexivity. Qed.

Lemma anon_one m :
  run AguaCheckerInlinedProgram 1 "intern_nanon" [] m = Error OutOfFuel.
Proof.
  rewrite (@run_lookup _ _ _ _ _ _ inlined_nanon_lookup), exec_unroll.
  cbn [body exactNullaryIntern nullaryInternBody nullaryFindCall step evalArgs evalE bind].
  unfold invoke. rewrite nanon_find_lookup. reflexivity.
Qed.

Theorem initial_reader input pins extra fuel :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Z.of_nat (List.length pins) < wordModulus ->
  oneName fuel (W 0) (presized input pins) =
    if (fuel <? 4)%nat then Error OutOfFuel else readerResult (nstrPushed input pins).
Proof.
  intros Match Fits. destruct fuel as [|[|[|[|k]]]].
  - apply zero_reader.
  - rewrite one_name_step, (proj1 (first_two_tags input pins extra Match)).
    cbn [bind]. unfold readBranch. rewrite zero_reader. reflexivity.
  - rewrite (first_reader_calls input pins extra 0 Match), anon_zero. reflexivity.
  - rewrite (first_reader_calls input pins extra 1 Match), anon_one. reflexivity.
  - exact (read_initial input pins extra k Match Fits).
Qed.

End AguaLInitialReader.
