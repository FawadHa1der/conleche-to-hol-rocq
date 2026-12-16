(** On level insertions only the original child handles remain to
    be located in the pre-call graph. All reached name pushes and
    nullary and parameter level pushes extend their stores directly. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinReach AguaLPendingPinLiteral AguaLPendingPinResources
  AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint AguaLPendingPinSlices
  AguaLPendingPinTargets AguaLPendingPinResidual AguaLArenaHandle
  AguaLArenaNamePoolBounded AguaLArenaStringPushPrefix AguaLPendingSlicePush
  AguaLPendingPinNamesLevels AguaLPendingPinAnon AguaCheckerSourceProgram
  AguaLArenaLevelGraphClosed AguaLPendingPinSeven AguaLPendingPinString
  AguaLPendingPinNumber AguaLPendingPinZero AguaLPendingPinParam
  AguaLPendingPinSucc AguaLPendingPinBinary.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinReach AguaLPendingPinLiteral AguaLPendingPinResources
  AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint AguaLPendingPinSlices
  AguaLPendingPinTargets AguaLPendingPinResidual AguaLArenaHandle
  AguaLArenaNamePoolBounded AguaLArenaStringPushPrefix AguaLPendingSlicePush.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLArenaLevelGraphClosed.
Module AguaLPendingPinChildren.
Local Notation P := AguaCheckerSourceProgram.


Definition Children c y (tail:list word) :=
  match c with
  | CSucc => forall key j, tail = [key;j] -> LevelPresent (lg y) key
  | CMax | CIMax => forall a b j, tail = [a;b;j] ->
       LevelPresent (lg y) a /\ LevelPresent (lg y) b
  | _ => True
  end.
Definition Remaining x fuel initial :=
  forall owner k outputs c args s tail replies t y,
    (c = CSucc \/ c = CMax \/ c = CIMax) ->
    site fuel initial owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
    evalArgs args s = Ok (W 0 :: tail) ->
    invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
    Resources (heap s) -> Observed y (heap s) -> Closed y -> Grows x y ->
    Children c y tail.

Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem sufficient x fuel initial :
  Remaining x fuel initial -> AguaLPendingPinSeven.Remaining x fuel initial.
Proof.
  intros Child owner k outputs c args s tail replies t y NotAnon Kind Path Args Run Live Obs Off Grow.
  specialize (Child owner k outputs c args s tail replies t y).
  assert (Given : (c = CSucc \/ c = CMax \/ c = CIMax) -> Children c y tail).
  { intro Selected. exact (Child Selected Path Args Run Live Obs Off Grow). }
  clear Child. destruct c;
    try solve [destruct Kind as [Wrong|Wrong]; discriminate Wrong].
  - exact (AguaLPendingPinZero.target _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (AguaLPendingPinSucc.target _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off
      (Given (or_introl eq_refl))).
  - exact (AguaLPendingPinBinary.target false _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off
      (Given (or_intror (or_introl eq_refl)))).
  - exact (AguaLPendingPinBinary.target true _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off
      (Given (or_intror (or_intror eq_refl)))).
  - exact (AguaLPendingPinParam.target _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (False_rect _ (NotAnon eq_refl)).
  - exact (AguaLPendingPinString.target _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (AguaLPendingPinNumber.target _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
Qed.

Theorem intern x fuel first pv pinned :
  Observed x (heap first) -> Closed x -> Resources (heap first) ->
  Remaining x fuel (heap first) ->
  invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
  Current x (heap pinned).
Proof.
  intros Before Off Live Rules Run.
  exact (AguaLPendingPinSeven.intern _ _ _ _ _ Before Off Live (sufficient _ _ _ Rules) Run).
Qed.
End AguaLPendingPinChildren.
Print Assumptions AguaLPendingPinChildren.sufficient AguaLPendingPinChildren.intern.
