(** Project the actual remaining check_a statement. The three siblings
    intern_reserved_pins, builtin_prelude and front_run all run at one
    source depth. Restore the caller locals between them and preserve
    the nonzero front result's early return. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLModeDispatch AguaLCheckModeProgram
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames
  X64RomPairRun X64DriverRomLs X64FrontRun AguaCheckerInlinedProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLModeDispatch AguaLCheckModeProgram
  AguaLCheckLoadedPresize AguaLCheckLoadedIntern AguaLCheckLoadedNames
  X64RomPairRun X64DriverRomLs X64FrontRun.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedFront.
Local Notation P := AguaCheckerInlinedProgram.
Local Notation Reply := (result (list word * mem)).

Definition rejectFront :=
  Ite (Compare Ne (Var 1) (Const (W 0))) (Return [Const (W 1)]) Skip.
Definition installTail :=
  match internTail with Seq _ (Seq _ (Seq _ (Seq _ (Seq _ t)))) => t | _ => Skip end.
Definition afterAccept :=
  Seq (Call [2%nat] "prepare_prelude" []) (Seq (Call [2%nat] "intern_all_pins" []) installTail).
Lemma actual_frontend :
  internTail = Seq (Call [2%nat] "builtin_prelude" [])
    (Seq (Call [1%nat] "front_run" []) (Seq rejectFront afterAccept)).
Proof. reflexivity. Qed.
Lemma install_tail :
  installTail =
    Seq (Assign 3 (Ld64 67 (Const (W 0))))
      (Seq (Call [4%nat] "install_fold_go" [Const (W 0);Var 3;Const (W 0)])
        (Seq (Call [2%nat] "par_compact" [Var 4;Var 0])
          (Return [Binary BAdd (Const (W 9223372036854775808)) (Ld64 1 (Const (W 130)))]))).
Proof. reflexivity. Qed.

Local Opaque AguaCheckerInlinedProgram exec run invoke internTail installTail
  secondDepth evalCmp.
Definition response k tail s := mapResult firstResult (bodyResult (step P (exec P k) tail s)).
Definition give s i v h := setLoc (State h (locals s)) i v.
Definition onResult (r : Reply) (next : word -> mem -> Reply) :=
  match r with Error e => Error e | Ok (vs,h) => next (hd (W 0) vs) h end.
Definition afterFrontValue k s x h :=
  if evalCmp Ne x (W 0) then Ok ([W 1],h) else response k afterAccept (give s 1 x h).
Definition afterBuiltinValue k s x h :=
  onResult (run P k "front_run" [] h) (afterFrontValue k (give s 2 x h)).
Definition afterReservedValue k s x h :=
  onResult (run P k "builtin_prelude" [] h) (afterBuiltinValue k (give s 2 x h)).

Lemma nullary_step k i f tail s next :
  (forall x m, response k tail (give s i x m) = next x m) ->
  response k (Seq (Call [i] f []) tail) s =
    onResult (run P k f [] (heap s)) next.
Proof.
  intro Cont. unfold response.
  rewrite (call_resume P k [i] f [] tail s [] eq_refl).
  destruct (run P k f [] (heap s)) as [[vs m]|e]; [|reflexivity].
  exact (Cont (hd (W 0) vs) m).
Qed.

Lemma after_accept_calls k s :
  response k afterAccept s =
    onResult (run P k "prepare_prelude" [] (heap s)) (fun prep a =>
    onResult (run P k "intern_all_pins" [] a) (fun allPins m =>
      response k installTail (give (give s 2 prep a) 2 allPins m))).
Proof.
  unfold afterAccept. apply nullary_step. intros x a.
  exact (nullary_step k 2 "intern_all_pins" installTail (give s 2 x a)
    (fun y m => response k installTail (give (give s 2 x a) 2 y m))
    (fun _ _ => eq_refl)).
Qed.
Local Opaque afterAccept.

Lemma front_test k s x h :
  response k (Seq rejectFront afterAccept) (give s 1 x h) = afterFrontValue k s x h.
Proof.
  unfold response, rejectFront, give, afterFrontValue.
  cbn [step evalC evalArgs evalE bind locals setLoc Nat.eqb].
  destruct (evalCmp Ne x (W 0)); reflexivity.
Qed.

Theorem run_frontend k s :
  response k internTail s =
  onResult (run P k "builtin_prelude" [] (heap s)) (afterBuiltinValue k s).
Proof.
  rewrite actual_frontend. apply nullary_step. intros x a.
  unfold afterBuiltinValue.
  change (response k (Seq (Call [1%nat] "front_run" []) (Seq rejectFront afterAccept))
    (give s 2 x a) =
    onResult (run P k "front_run" [] (heap (give s 2 x a))) (afterFrontValue k (give s 2 x a))).
  apply nullary_step. intros y m. exact (front_test k (give s 2 x a) y m).
Qed.

Lemma walk_frontend input pins initial k :
  walkContinuation input pins initial k =
    onResult (run P (Datatypes.S k) "intern_reserved_pins" [] (presized input pins))
      (afterReservedValue (Datatypes.S k) (internEntry input pins initial)).
Proof.
  unfold walkContinuation. rewrite run_reserved, both_traversals.
  destruct (reservedWalk input pins k) as [[vs m]|e]; [|reflexivity].
  exact (run_frontend (Datatypes.S k)
    (give (internEntry input pins initial) 2 (hd (W 0) vs) m)).
Qed.

Theorem published_frontend input pins initial h :
  fullCall input pins = Ok ([W 0],h) ->
  walkContinuation input pins initial secondDepth =
    onResult (frontInline "builtin_prelude" h)
      (afterBuiltinValue frontDepth (give (internEntry input pins initial) 2 (W 0) h)).
Proof.
  intro Value. rewrite walk_frontend.
  change (onResult (fullCall input pins)
    (afterReservedValue (Datatypes.S secondDepth) (internEntry input pins initial)) =
    onResult (frontInline "builtin_prelude" h)
      (afterBuiltinValue frontDepth (give (internEntry input pins initial) 2 (W 0) h))).
  rewrite Value. reflexivity.
Qed.

End AguaLCheckLoadedFront.
