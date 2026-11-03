(** An arbitrary concrete frame determines a source-local environment.
    This construction uses the actual operand values and needs no choice or
    functional extensionality axiom. Unowned stack operands are rejected by
    the finite ownership premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLOperands AguaLCompileContext AguaLLocalTarget AguaLLocalState.
Import ListNotations X64Words X64 AguaLOperands AguaLCompileContext AguaLLocalTarget AguaLLocalState.
Set Implicit Arguments.
Module AguaLMachineLocals.
Definition machineLocals c d x := match operandValue d (RM (localRM c x)) with Some v=>v|None=>W 0 end.
Definition machineSource m c d := AguaL.State m (machineLocals c d).
Lemma owned_local_value c d x : localOwned c x d -> exists v,localValue c x d v.
Proof.
  unfold localOwned,localValue,localRM; destruct (lookupAlloc x (allocation c)) as [r|] eqn:E; intro Owned.
  - exists (regs d r); reflexivity.
  - destruct Owned as [z Load]; exists (W z); cbn [operandValue]; rewrite Load; reflexivity.
Qed.
Theorem machine_locals_represented m c d : (forall x,(x<localsCount c)%nat -> localOwned c x d) ->
  LocalsAt c (machineSource m c d) d.
Proof.
  intros Owned x X; destruct (@owned_local_value c d x (Owned x X)) as [v V].
  unfold localValue in V|-*; cbn [machineSource AguaL.locals]; unfold machineLocals; rewrite V; reflexivity.
Qed.
End AguaLMachineLocals.
