(** Exact source continuation after intern_all_pins. The load of
    array 67 still has its own error case. Both calls use the original
    sibling depth and propagate any error. The final expression reads
    the heap returned by par_compact. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CompilerBin X64RomPairRun X64ReservedTrace
  X64FrontRun AguaL AguaLModeDispatch AguaLCheckModeProgram AguaLCheckLoadedPins
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLCheckLoadedFront
  AguaCheckerInlinedData AguaCheckerInlinedProgram.
Import ListNotations X64Words X64CompilerBin X64RomPairRun X64ReservedTrace X64FrontRun
  AguaL AguaLModeDispatch AguaLCheckModeProgram AguaLCheckLoadedPins AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLCheckLoadedFront.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallSource.
Local Notation P := AguaCheckerInlinedProgram.
Local Opaque AguaCheckerInlinedProgram AguaCheckerInlinedData0001 exec run invoke
  frontDepth secondDepth installTail ld64.

Definition foldCall count m :=
  run P frontDepth "install_fold_go" [W 0; count; W 0] m.
Definition compactCall v arg m :=
  run P frontDepth "par_compact" [v; arg] m.
Definition compactValue : Branch :=
  fun _ m => mapResult (fun x => ([add (W 9223372036854775808) x],m))
    (ld64 m (tier0 1) (W 130)).
Definition foldValue arg : Branch :=
  fun v m => onResult (compactCall v arg m) compactValue.
Definition sourceAt input pins count m :=
  forall initial, X64.regs (X64.machine initial) X64.RDI = W 0 ->
    walkContinuation input pins initial secondDepth =
      onResult (foldCall count m) (foldValue (W 0)).

Definition installResult :=
  Return [Binary BAdd (Const (W 9223372036854775808)) (Ld64 1 (Const (W 130)))].
Definition compactTail :=
  Seq (Call [2%nat] "par_compact" [Var 4; Var 0]) installResult.
Definition foldTail :=
  Seq (Call [4%nat] "install_fold_go" [Const (W 0); Var 3; Const (W 0)]) compactTail.

Lemma install_tail_shape :
  installTail = Seq (Assign 3 (Ld64 67 (Const (W 0)))) foldTail.
Proof. exact install_tail. Qed.

Lemma response_call k slots args values f tail s :
  evalArgs args s = Ok values ->
  response k (Seq (Call [slots] f args) tail) s =
    onResult (run P k f values (heap s))
      (fun v m => response k tail (give s slots v m)).
Proof.
  intro Args. unfold response.
  rewrite (call_resume P k [slots] f args tail s values Args).
  destruct (run P k f values (heap s)) as [[vs m]|e]; reflexivity.
Qed.

Lemma final_response s x m :
  response frontDepth installResult (give s 2 x m) = compactValue x m.
Proof.
  unfold response, installResult, compactValue.
  cbn [step evalE evalArgs bind give setLoc heap].
  destruct (ld64 m (tier0 1) (W 130)); reflexivity.
Qed.

Lemma compact_response s v m :
  response frontDepth compactTail (give s 4 v m) = foldValue (locals s 0) v m.
Proof.
  unfold compactTail, foldValue, compactCall.
  rewrite (response_call frontDepth 2 [Var 4; Var 0] [v; locals s 0]
    "par_compact" installResult (give s 4 v m) eq_refl).
  change (onResult (run P frontDepth "par_compact" [v; locals s 0] m)
    (fun x h => response frontDepth installResult (give (give s 4 v m) 2 x h)) =
    onResult (run P frontDepth "par_compact" [v; locals s 0] m) compactValue).
  destruct (run P frontDepth "par_compact" [v; locals s 0] m) as [[vs h]|e].
  - exact (final_response (give s 4 v m) (hd (W 0) vs) h).
  - reflexivity.
Qed.

Lemma fold_response s count :
  response frontDepth foldTail (setLoc s 3 count) =
    onResult (foldCall count (heap s)) (foldValue (locals s 0)).
Proof.
  unfold foldTail, foldCall.
  rewrite (response_call frontDepth 4 [Const (W 0); Var 3; Const (W 0)]
    [W 0; count; W 0] "install_fold_go" compactTail (setLoc s 3 count) eq_refl).
  change (onResult (run P frontDepth "install_fold_go" [W 0; count; W 0] (heap s))
    (fun v h => response frontDepth compactTail (give (setLoc s 3 count) 4 v h)) =
    onResult (run P frontDepth "install_fold_go" [W 0; count; W 0] (heap s))
      (foldValue (locals s 0))).
  destruct (run P frontDepth "install_fold_go" [W 0; count; W 0] (heap s))
    as [[vs h]|e].
  - exact (compact_response (setLoc s 3 count) (hd (W 0) vs) h).
  - reflexivity.
Qed.

Lemma first_load k tail s :
  response k (Seq (Assign 3 (Ld64 67 (Const (W 0)))) tail) s =
    match ld64 (heap s) (tier0 67) (W 0) with
    | Error e => Error e
    | Ok count => response k tail (setLoc s 3 count)
    end.
Proof.
  unfold response. cbn [step evalE bind].
  destruct (ld64 (heap s) (tier0 67) (W 0)); reflexivity.
Qed.

Theorem install_response s :
  response frontDepth installTail s =
    match ld64 (heap s) (tier0 67) (W 0) with
    | Error e => Error e
    | Ok count => onResult (foldCall count (heap s)) (foldValue (locals s 0))
    end.
Proof.
  rewrite install_tail_shape, first_load.
  destruct (ld64 (heap s) (tier0 67) (W 0)); [apply fold_response|reflexivity].
Qed.

(** All pin-loop updates affect only local 5. In particular, the
    argument supplied by the dispatcher survives the entire loop. *)
Lemma advanced_argument rom s : locals (advanced rom s) 0 = locals s 0.
Proof.
  revert s. induction rom as [|b bs IH]; intro s; [reflexivity|].
  cbn [advanced]. rewrite IH. reflexivity.
Qed.

Lemma intern_argument input pins initial :
  locals (internEntry input pins initial) 0 = X64.regs (X64.machine initial) X64.RDI.
Proof.
  assert (Keep : forall rom m s,
    locals (setLoc (State m (locals (pinsDone rom s))) 2 (W 0)) 0 = locals s 0).
  { intros rom m s.
    change (locals (advanced rom (start5 s)) 0 = locals s 0).
    rewrite advanced_argument. reflexivity. }
  exact (Keep AguaCheckerInlinedData0001 (AguaLCheckLoadedPresize.presized input pins)
    (pinsEntry input pins initial)).
Qed.

End AguaLInstallSource.
