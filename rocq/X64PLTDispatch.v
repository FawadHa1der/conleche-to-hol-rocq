(** Choose the live GOT slot from the branch inputs and execute the
    next JMP. This holds for all six direct output CALL sites. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64MainMoves
  X64CallerExecution X64OutputSteps X64OutputPaths X64OutputTagged
  X64PrintGuard X64OutputBoundary X64PLTImage X64PLTExecution.
Import X64Words X64 X64ExecutionBound X64MainMoves X64CallerExecution
  X64OutputSteps X64OutputPaths X64OutputTagged X64PrintGuard X64OutputBoundary
  X64PLTImage X64PLTExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PLTDispatch.

Definition usesPuts d :=
  accepted (regs d RDI) (regs d RSI) || X64Words.eqb (regs d RSI) (W 1).
Definition stub d := if usesPuts d then 2633632 else 2633456.
Definition slot d := if usesPuts d then 2642560 else 2642472.
Definition dispatched (value : Z -> word) d out :=
  State (machine out) (value (slot d)).

Lemma stub_pc b d out : Output b d out -> pc out = site b (stub d).
Proof.
  unfold stub,usesPuts,Output.
  destruct (accepted (regs d RDI) (regs d RSI)); [intros H; exact (proj1 H)|].
  destruct (X64Words.eqb (regs d RSI) (W 1)); [intros H; exact (proj1 H)|].
  destruct (X64Words.eqb (regs d RSI) (W 0)); intros H; exact (proj1 (proj1 H)).
Qed.

Lemma slot_pointer b value d out :
  PLTLoaded b value (dmem (machine out)) ->
  load 8 (dmem (machine out)) (site b (slot d)) = Some (U (value (slot d))).
Proof. intros [_ [_ [F P]]]. unfold slot. destruct (usesPuts d); assumption. Qed.

Theorem plt_dispatch b value d out bits :
  Output b d out -> PLTLoaded b value (dmem (machine out)) ->
  drive pltExecute 1 out bits = Some (dispatched value d out,bits).
Proof.
  intros Result Loaded. pose proof (stub_pc b d out Result) as PC.
  destruct out as [e p]. cbn [pc] in PC. subst p.
  unfold stub, dispatched, slot. cbn [machine drive].
  destruct (usesPuts d).
  - rewrite (puts_step b value e bits Loaded). reflexivity.
  - rewrite (printf_step b value e bits Loaded). reflexivity.
Qed.

Theorem to_resolver_value b value d first steps out bits last :
  drive callerExecute steps first bits = Some (out,last) ->
  Output b d out -> PLTLoaded b value (dmem (machine out)) ->
  drive pltExecute (steps+1) first bits = Some (dispatched value d out,last).
Proof.
  intros Run Result Loaded.
  exact (drive_more _ _ _ _ _ _ _ _ _ (lift_caller _ _ _ _ Run)
    (plt_dispatch b value d out last Result Loaded)).
Qed.

End X64PLTDispatch.
Print Assumptions X64PLTDispatch.plt_dispatch X64PLTDispatch.to_resolver_value.
