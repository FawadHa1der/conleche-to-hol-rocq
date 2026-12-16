(** After discharging CAnon from the real find/push path, only two name
    constructors and five level constructors need a target proof. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinReach AguaLPendingPinLiteral AguaLPendingPinResources
  AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint AguaLPendingPinSlices
  AguaLPendingPinTargets AguaLPendingPinResidual AguaLArenaHandle
  AguaLArenaNamePoolBounded AguaLArenaStringPushPrefix AguaLPendingSlicePush
  AguaLPendingPinNamesLevels AguaLPendingPinAnon AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinReach AguaLPendingPinLiteral AguaLPendingPinResources
  AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint AguaLPendingPinSlices
  AguaLPendingPinTargets AguaLPendingPinResidual AguaLArenaHandle
  AguaLArenaNamePoolBounded AguaLArenaStringPushPrefix AguaLPendingSlicePush.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinSeven.
Local Notation P := AguaCheckerSourceProgram.

Definition Remaining x fuel initial :=
  forall owner k outputs c args s tail replies t y,
    c <> CAnon -> (constructorKind c = NameKind \/ constructorKind c = LevelKind) ->
    site fuel initial owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
    evalArgs args s = Ok (W 0 :: tail) ->
    invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
    Resources (heap s) -> Observed y (heap s) -> Closed y -> Grows x y ->
    Target c y (heap t).

Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem sufficient x fuel initial :
  Remaining x fuel initial -> AguaLPendingPinNamesLevels.NamesLevels x fuel initial.
Proof.
  intros Other owner k outputs c args s tail replies t y Kind Path Args Run Live Obs Off Grow.
  destruct (cases c CAnon) as [Same|Different].
  - subst c. exact (AguaLPendingPinAnon.target _ _ _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (Other owner k outputs c args s tail replies t y Different Kind Path Args Run Live Obs Off Grow).
Qed.

Theorem intern x fuel first pv pinned :
  Observed x (heap first) -> Closed x -> Resources (heap first) ->
  Remaining x fuel (heap first) ->
  invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
  Current x (heap pinned).
Proof.
  intros Before Off Live Rules Run.
  exact (AguaLPendingPinNamesLevels.intern _ _ _ _ _ Before Off Live
    (sufficient _ _ _ Rules) Run).
Qed.
End AguaLPendingPinSeven.
Print Assumptions AguaLPendingPinSeven.sufficient AguaLPendingPinSeven.intern.
