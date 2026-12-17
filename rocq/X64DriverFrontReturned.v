(** Consume the existing slot-carrying reserved trace. No assumed
    return word, local or successful call is needed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64InternCallBytes X64PinObservation X64RomPairFrame X64RomPairRun
  X64ReservedCall X64ReservedTrace X64DriverRomLs X64RomPublishResult X64CheckAReturned
  X64FrontCallFrame X64DriverFrontPair X64FrontDecisionSteps X64FrontDecisionFrame
  X64DriverFrontDecision X64FrontRejectSource AguaL AguaLReservedTail AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckerCallBytes X64InternCallBytes X64PinObservation X64RomPairFrame X64RomPairRun
  X64ReservedCall X64ReservedTrace X64DriverRomLs X64RomPublishResult
  X64FrontCallFrame X64DriverFrontPair X64FrontDecisionSteps X64FrontDecisionFrame
  X64DriverFrontDecision X64FrontRejectSource AguaLReservedTail.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverFrontReturned.
Local Opaque drive numericExecute secondDepth fullCall written checkResult checkOriginal.

Theorem observe_returned b G input pins y bits ls zero n u rest m :
  Setup b G ->
  X64CheckAReturned.Returned b G input pins y bits (afterInternCall b) ls zero n u rest m ->
  exists ticks final last,
    drive numericExecute ticks u rest = Some (final,last) /\
    drive numericExecute (n + ticks) y bits = Some (final,last) /\
    ((ticks = 4%nat /\ GuardRejected b G m 4 (machine u) final /\
        fullCall input pins = AguaL.Error (AguaL.Aborted (W 0))) \/
     (ticks = 19%nat /\ Published b G m (machine u) ls zero (afterInternCall b) final /\
        Outer b final /\ U (regs (machine final) R14) <= 4611686018427366514 /\
        fullCall input pins = AguaL.Ok ([W 0], written m ls zero (regs (machine u) RAX)) /\
        Observed b G input pins y bits (written m ls zero (regs (machine u) RAX)))).
Proof.
  intros SetupOk (ticks & final & last & Trace & Prior & Branches).
  exists ticks,final,last. split; [exact Trace|]. split; [exact Prior|].
  destruct Branches as [AbortGuard|[Ticks [Pub [Ret [Arg [Bound Value]]]]]].
  - left. exact AbortGuard.
  - right. split; [exact Ticks|]. split; [exact Pub|].
    split; [exact (conj Ret Arg)|]. split; [exact Bound|]. split; [exact Value|].
    pose proof (after_published _ _ _ _ _ _ _ _ _ _ SetupOk Prior
      (published_caller _ _ _ _ _ _ _ Pub Bound) Value) as Pair.
    exact (observe_pair _ _ _ _ _ _ _ _ _ _ SetupOk (conj Ret Arg) Pair).
Qed.

(** Project the nonzero front_run branch, including both full check
    programs at their respective depths. The original reader inputs imply
    both pin facts, since their length bound is the stricter halfModulus. *)
Theorem observe_rejection b G input pins extra y bits h a t prefix u rest m :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  DecisionObserved b G input pins y bits h a t prefix u rest m ->
  frontPass (machine u) = false ->
  exists final last,
    drive numericExecute 7 u rest = Some (final,last) /\
    drive numericExecute (prefix + 7) y bits = Some (final,last) /\
    Rejected b G m (machine u) final /\
    pc final = afterCall b /\ regs (machine final) RAX = W 1 /\
    Distance G (machine final) = 1073741824 /\
    checkResult input pins secondDepth = AguaL.Ok ([W 1],m) /\
    checkOriginal input pins = AguaL.Ok ([W 1],m).
Proof.
  intros Fit Match (ticks & final & last & Trace & Total & Branches) Fail.
  destruct Branches as [[_ [Ticks [Result [Ret Value]]]]|[Pass _]].
  - subst ticks. exists final,last.
    split; [exact Trace|]. split; [exact Total|]. split; [exact Result|].
    split; [exact Ret|]. split; [exact (rej_rax _ _ _ _ _ Result)|].
    split; [exact (rej_space _ _ _ _ _ Result)|].
    exact (rejected_program input pins extra u m Fit Match Value).
  - rewrite Fail in Pass. discriminate.
Qed.

End X64DriverFrontReturned.
