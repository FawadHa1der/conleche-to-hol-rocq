(** The executable allocOk check guarantees that every allocated parameter
    already resides in the register supplied by the calling convention. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64 AguaL AguaLCompileContext AguaLGenInto AguaLCommandRegisters AguaLAllocationUses
  AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLRegisterParameters.
Import ListNotations X64 AguaLCompileContext AguaLGenInto AguaLCommandRegisters AguaLAllocationUses AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLRegisterParameters.
Set Implicit Arguments.
Module AguaLAllocatedParameters.
Lemma function_alloc_parameter fd x r : (x<AguaL.nparams fd)%nat ->
  lookupAlloc x (functionAllocation fd)=Some r -> nth_error argRegs x=Some r.
Proof.
  intros Bound; unfold functionAllocation; destruct (negb (stmtCalls (AguaL.body fd)) &&
    allocOk (AguaL.nparams fd) (leafAllocation fd) && tierFree (tierOf fd) (leafAllocation fd)) eqn:Chosen;
    [|discriminate]. intro Lookup.
  apply andb_true_iff in Chosen; destruct Chosen as [Chosen Free]; apply andb_true_iff in Chosen; destruct Chosen as [_ Ok].
  destruct (@allocOk_components (AguaL.nparams fd) (leafAllocation fd) Ok) as [Members _].
  destruct (Members x r (@lookupAlloc_member x (leafAllocation fd) r Lookup)) as [_ [No|Yes]]; [lia|exact Yes].
Qed.
Lemma firstn_lookup A (xs:list A) n j v : nth_error (firstn n xs) j=Some v ->
  (j<n)%nat /\ nth_error xs j=Some v.
Proof.
  revert xs j; induction n as [|n IH]; intros xs j H.
  - destruct j; discriminate.
  - destruct xs as [|x xs]; [destruct j; discriminate|].
    destruct j as [|j]; [cbn in H; split; [lia|exact H]|].
    cbn in H; destruct (IH xs j H) as [Bound Eq]; split; [lia|exact Eq].
Qed.
Theorem function_parameter_allocation c fd : allocation c=functionAllocation fd ->
  ParameterAllocation c 0 (firstn (AguaL.nparams fd) argRegs).
Proof.
  intros Alloc j r q R Q; cbn in Q; rewrite Alloc in Q.
  destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r R) as [Bound Original].
  pose proof (@function_alloc_parameter fd j q Bound Q) as Eq; congruence.
Qed.
Print Assumptions function_parameter_allocation.
End AguaLAllocatedParameters.
