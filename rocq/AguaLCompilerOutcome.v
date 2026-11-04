(** External result ABI is addressed by the layout, not the current R15:
    ca_finish restores the caller's R15 before the harness observes results. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLTable AguaLStatementContract
  AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 AguaLCompileContext AguaLTable AguaLStatementContract AguaLPhysicalLayout AguaLPhysicalMemory.
Set Implicit Arguments.
Module AguaLCompilerOutcome.
Definition ProgramResultAt G d i v := if (i<?maxRes)%nat then regs d (resReg i)=v
  else load 8 (dmem d) (address (resultAddress G i))=Some (U v).
Definition ProgramResults G vs d := (List.length vs<=nres (layoutTable G))%nat /\
  forall i,(i<nres (layoutTable G))%nat -> ProgramResultAt G d i (nth i vs (W 0)).
Definition OutcomeRel G (r:AguaL.result (list word*AguaL.mem)) d := match r with
| AguaL.Ok (vs,m)=>regs d RDX=W 0 /\ ProgramResults G vs d /\ MemRel G m (dmem d)
| AguaL.Error AguaL.OutOfFuel=>False
| AguaL.Error e=>regs d RDX=W 2 /\ regs d RAX=errorCode e end.
Definition ProgramOutcome G r d := regs d RDX=W 1 \/ OutcomeRel G r d.
Theorem program_outcome_frame G r d u : dmem u=dmem d -> regs u RAX=regs d RAX -> regs u RDX=regs d RDX ->
  (forall i,regs u (resReg i)=regs d (resReg i)) -> ProgramOutcome G r d -> ProgramOutcome G r u.
Proof.
  intros Memory RAX RDX Results [Fuel|Outcome]; [left; rewrite RDX; exact Fuel|right].
  destruct r as [[vs m]|e].
  - destruct Outcome as [Status [[Count Values] Mem]]; split; [rewrite RDX; exact Status|split; [split; [exact Count|]|rewrite Memory; exact Mem]].
    intros i I; specialize (Values i I); unfold ProgramResultAt in *; destruct (i<?maxRes)%nat; [rewrite Results|rewrite Memory]; exact Values.
  - destruct e; try contradiction; cbn [OutcomeRel] in *; rewrite RDX,RAX; exact Outcome.
Qed.
Print Assumptions program_outcome_frame.
End AguaLCompilerOutcome.
