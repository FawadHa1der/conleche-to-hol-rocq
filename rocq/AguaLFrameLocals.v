(** The actual prologue produces owned local/temporary slots and a concrete
    initial source-local representation. Frameless functions need no stack
    ownership because computed allocation covers every local. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Hoare X64RegFrame AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalState
  AguaLTemps AguaLArithmetic AguaLActualTemps AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction
  AguaLFunctionPrologue AguaLMachineLocals AguaLStackOwnership.
Import ListNotations X64Words X64 X64Memory X64Hoare X64RegFrame AguaLCompileContext AguaLLocalTarget AguaLLocalState
  AguaLTemps AguaLArithmetic AguaLActualTemps AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction
  AguaLFunctionPrologue AguaLMachineLocals AguaLStackOwnership.
Set Implicit Arguments.
Module AguaLFrameLocals.
Definition PrologueOwned fd d := if frameless fd then True else
  FrameOwned d (frameBase fd (regs d RSP)) (functionFrame fd).
Lemma frame_after_prologue fd d t A : PrologueOwned fd d -> RegFrame A d t ->
  regs t RSP=frameBase fd (regs d RSP) -> frameless fd=false -> FrameOwned t (regs t RSP) (functionFrame fd).
Proof.
  intros Own Frame SP NoFrame j J; unfold PrologueOwned in Own; rewrite NoFrame in Own.
  unfold X64MemoryOwnership.X64MemoryOwnership.Owned; rewrite (rf_memory Frame),SP; apply Own; exact J.
Qed.
Lemma locals_owned_after_prologue c fd d t A : localsCount c=AguaL.nlocals fd -> allocation c=functionAllocation fd ->
  PrologueOwned fd d -> RegFrame A d t -> regs t RSP=frameBase fd (regs d RSP) ->
  forall x,(x<localsCount c)%nat -> localOwned c x t.
Proof.
  intros NL AL Own Frame SP x X; unfold localOwned; destruct (lookupAlloc x (allocation c)) as [r|] eqn:E; [exact I|].
  destruct (frameless fd) eqn:NoFrame.
  - destruct (@frameless_locals fd NoFrame x ltac:(lia)) as [r R]; rewrite AL,R in E; discriminate.
  - rewrite local_slot_offset; apply frame_word_owned with (words:=functionFrame fd).
    + eapply frame_after_prologue; eauto.
    + unfold functionFrame; lia.
Qed.
Lemma reserves_after_prologue c fd d t A : localsCount c=AguaL.nlocals fd -> allocation c=functionAllocation fd ->
  resultCount c=statementResults (AguaL.body fd) -> PrologueOwned fd d -> RegFrame A d t ->
  regs t RSP=frameBase fd (regs d RSP) ->
  Reserves (regs t RSP) (localsCount c) (tempsS (allocation c) (resultCount c) (AguaL.body fd)) t.
Proof.
  intros NL AL NR Own Frame SP j J; rewrite AL,NR in J; destruct (frameless fd) eqn:NoFrame.
  - pose proof NoFrame as Def; unfold frameless in Def; apply andb_true_iff in Def; destruct Def as [_ Temps].
    apply Nat.eqb_eq in Temps; lia.
  - unfold tmpAddr; apply frame_word_owned with (words:=functionFrame fd).
    + eapply frame_after_prologue; eauto.
    + unfold functionFrame; lia.
Qed.
Theorem functionPrologue_locals c stacks f fd m d limit : localsCount c=AguaL.nlocals fd -> allocation c=functionAllocation fd ->
  resultCount c=statementResults (AguaL.body fd) -> PrologueOwned fd d -> ProloguePre c stacks f fd d limit ->
  Triple (functionPrologue c stacks f fd) (fun t=>t=d)
    (fun t=>RegValue prologueRegisters d t RSP (frameBase fd (regs d RSP)) /\
      LocalsAt c (machineSource m c t) t /\
      Reserves (regs t RSP) (localsCount c) (tempsS (allocation c) (resultCount c) (AguaL.body fd)) t).
Proof.
  intros NL AL NR Own P; eapply triple_weaken; [intros t E; exact E| |apply functionPrologue_correct with (limit:=limit); exact P].
  intros t V; split; [exact V|split].
  - apply machine_locals_represented; eapply locals_owned_after_prologue; [exact NL|exact AL|exact Own|exact (rv_frame V)|exact (rv_value V)].
  - eapply reserves_after_prologue; [exact NL|exact AL|exact NR|exact Own|exact (rv_frame V)|exact (rv_value V)].
Qed.
Print Assumptions functionPrologue_locals.
End AguaLFrameLocals.
