(** The external harness observes one word and a status. Derive this
    scalar observation from the compiler's complete multiple-result
    contract, while retaining the source heap representation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLCompileContext AguaLStatementContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome.
Import ListNotations X64Words X64 AguaLTable AguaLCompileContext AguaLStatementContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome.
Set Implicit Arguments.
Module AguaLDriverOutcome.
Definition scalarResult (r:AguaL.result (list word*AguaL.mem)) :=
  AguaL.mapResult (fun vm=>(hd (W 0) (fst vm),snd vm)) r.
Definition ScalarOutcomeRel G (r:AguaL.result (word*AguaL.mem)) d := match r with
| AguaL.Ok (v,m)=>regs d RDX=W 0 /\ regs d RAX=v /\ MemRel G m (dmem d)
| AguaL.Error AguaL.OutOfFuel=>False
| AguaL.Error e=>regs d RDX=W 2 /\ regs d RAX=errorCode e end.
Definition ScalarOutcome G r d := regs d RDX=W 1 \/ ScalarOutcomeRel G r d.
Theorem program_scalar_outcome G r d : (0<nres (layoutTable G))%nat ->
  ProgramOutcome G r d -> ScalarOutcome G (scalarResult r) d.
Proof.
  intros Nonempty [Resource|Result]; [left; exact Resource|right].
  destruct r as [[vs m]|e].
  - destruct Result as [Status [[Count Values] Memory]].
    specialize (Values 0%nat Nonempty).
    assert (Value:regs d RAX=hd (W 0) vs) by (destruct vs; exact Values).
    split; [exact Status|split; assumption].
  - destruct e; exact Result.
Qed.
Theorem scalar_outcome_frame G r d u : dmem u=dmem d ->
  regs u RAX=regs d RAX -> regs u RDX=regs d RDX ->
  ScalarOutcome G r d -> ScalarOutcome G r u.
Proof.
  intros Memory AX DX [Resource|Result]; [left; rewrite DX; exact Resource|right].
  destruct r as [[v m]|e].
  - destruct Result as [Status [Value Heap]]; split; [rewrite DX; exact Status|].
    split; [rewrite AX; exact Value|rewrite Memory; exact Heap].
  - destruct e; try contradiction; cbn [ScalarOutcomeRel] in *; rewrite DX,AX; exact Result.
Qed.
Print Assumptions program_scalar_outcome.
Print Assumptions scalar_outcome_frame.
End AguaLDriverOutcome.
