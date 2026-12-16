(** The three output signatures reachable from the sequential branch.
    The interface mentions only machine arguments and output bytes. It
    does not inspect any source-level decision or identify a C runtime. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64PLTExecution
  X64OutputData X64MainReturnFrame.
Import ListNotations X64Words X64 X64ExecutionBound X64PLTExecution
  X64OutputData X64MainReturnFrame.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputService.

Definition arg s r xs :=
  CString (dmem (machine s)) (regs (machine s) r) xs.

(** The integer format has only one reachable value. In both variadic
    calls the vector argument count must be zero. Only the literal
    prefix of a two-string format is restricted to exclude percent.
    Percent signs inside the two string arguments are ordinary data. *)
Inductive Invocation (value : Z -> word) (s : state) : list Z -> Prop :=
| Puts : forall xs,
    pc s = value 2642560 ->
    arg s RDI xs ->
    Invocation value s (xs ++ [10])
| UnsignedOne :
    pc s = value 2642472 ->
    regs (machine s) RAX = W 0 ->
    arg s RDI [111;107;32;37;108;108;117;10] ->
    regs (machine s) RSI = W 1 ->
    Invocation value s [111;107;32;49;10]
| TwoStrings : forall pre sep msg,
    pc s = value 2642472 ->
    regs (machine s) RAX = W 0 ->
    ~ In 37 pre ->
    arg s RDI (pre ++ [37;115;37;115;10]) ->
    arg s RSI sep ->
    arg s RDX msg ->
    Invocation value s (pre ++ sep ++ msg ++ [10]).

Definition HasReturn s :=
  exists target, load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U target).

(** An actual external execution relation may have more events and
    outcomes. Success of the requested output, the resolver's choices,
    and preservation of the required bytes remain foreign obligations.
    Only reachable calls with a readable return word need service. No assumption concerns the final PC or return value. *)
Definition Service := state -> list Z -> state -> Prop.
Definition Serves entry value (act : Service) :=
  forall n bits s left xs,
    drive pltExecute n entry bits = Some (s,left) ->
    HasReturn s -> Invocation value s xs ->
    (exists bytes resumed, act s bytes resumed) /\
    (forall bytes resumed, act s bytes resumed ->
      bytes = xs /\ Restores 4194304 s resumed).
End X64OutputService.
