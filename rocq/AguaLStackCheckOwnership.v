(** Discharge prologue ownership and comparison premises from an ordinary
    non-wrapping owned stack interval and the exact required byte count. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompilerLeaf AguaLCompileContext
  AguaLLocalState AguaLArithmetic AguaLActualTemps AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction
  AguaLFunctionPrologue AguaLMachineLocals AguaLStackOwnership AguaLFrameLocals.
Import X64Words X64 X64Hoare X64RegFrame AguaLCompilerLeaf AguaLCompileContext AguaLLocalState AguaLArithmetic AguaLActualTemps
  AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLFunctionPrologue AguaLMachineLocals AguaLStackOwnership AguaLFrameLocals.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLStackCheckOwnership.
Definition requiredStack c stacks f fd := if frameless fd then 0 else
  if frameUnchecked c stacks f (functionFrame fd) then 8*Z.of_nat (functionFrame fd)
  else stackThreshold c (functionFrame fd).
Lemma required_nonnegative c stacks f fd : 0<=requiredStack c stacks f fd.
Proof. unfold requiredStack,stackThreshold; destruct (frameless fd); [lia|]; destruct (frameUnchecked c stacks f (functionFrame fd)); lia. Qed.
Lemma required_frame c stacks f fd : frameless fd=false ->
  8*Z.of_nat (functionFrame fd)<=requiredStack c stacks f fd.
Proof. intro E; unfold requiredStack; rewrite E; unfold stackThreshold; destruct (frameUnchecked c stacks f (functionFrame fd)); lia. Qed.
Lemma stack_distance_unsigned sp limit : U limit<=U sp -> U (sub sp limit)=U sp-U limit.
Proof. intro H; replace limit with (W (U limit)) at 1 by apply W_U; apply subtract_small; pose proof (U_range limit); lia. Qed.
Theorem prologue_stack_premises c stacks f fd d limit top : StackOwned d limit top ->
  U limit<=U (regs d RSP) -> U (regs d RSP)<=U top ->
  requiredStack c stacks f fd<=U (regs d RSP)-U limit ->
  load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  PrologueOwned fd d /\ ProloguePre c stacks f fd d limit.
Proof.
  intros Owned Lower Upper Room Limit; split.
  - unfold PrologueOwned; destruct (frameless fd) eqn:NoFrame; [exact I|].
    unfold frameBase; rewrite NoFrame; apply stack_owns_frame with (lo:=limit) (hi:=top); try assumption.
    pose proof (@required_frame c stacks f fd NoFrame); lia.
  - unfold ProloguePre; destruct (frameless fd) eqn:NoFrame; [exact I|].
    destruct (frameUnchecked c stacks f (functionFrame fd)) eqn:Checked; [exact I|]. split; [exact Limit|].
    unfold requiredStack in Room; rewrite NoFrame,Checked in Room.
    rewrite stack_distance_unsigned by exact Lower; rewrite U_W,Z.mod_small; [exact Room|].
    pose proof (U_range (regs d RSP)); pose proof (U_range limit); unfold stackThreshold in *; lia.
Qed.
Theorem functionPrologue_stack c stacks f fd m d limit top : localsCount c=AguaL.nlocals fd -> allocation c=functionAllocation fd ->
  resultCount c=statementResults (AguaL.body fd) -> StackOwned d limit top ->
  U limit<=U (regs d RSP) -> U (regs d RSP)<=U top ->
  requiredStack c stacks f fd<=U (regs d RSP)-U limit ->
  load 8 (dmem d) (addr d (slot R15 8))=Some (U limit) ->
  Triple (functionPrologue c stacks f fd) (fun t=>t=d)
    (fun t=>RegValue prologueRegisters d t RSP (frameBase fd (regs d RSP)) /\
      LocalsAt c (machineSource m c t) t /\
      Reserves (regs t RSP) (localsCount c) (tempsS (allocation c) (resultCount c) (AguaL.body fd)) t).
Proof.
  intros NL AL NR Owned Lower Upper Room Limit.
  destruct (@prologue_stack_premises c stacks f fd d limit top Owned Lower Upper Room Limit) as [Own Pre].
  apply functionPrologue_locals with (limit:=limit); assumption.
Qed.
Print Assumptions functionPrologue_stack.
End AguaLStackCheckOwnership.
