(** The upstream caller stack allowance pays for both the actual CALL word
    and any callee whose check was skipped by the compiler. *)
From Stdlib Require Import Bool.Bool NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CallHoare AguaL AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction
  AguaLPhysicalLayout AguaLStatementPost AguaLPhysicalCallPush AguaLNoCallFunctionComplete.
Import X64Words X64 X64CallHoare AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction
  AguaLPhysicalLayout AguaLStatementPost AguaLPhysicalCallPush AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLCallAllowance.
Local Opaque callState.
Definition CallAllowance G c d := (8+8*Z.of_nat (stackNeed c)<=U (regs d RSP)-Z.of_nat (stackLow G))%Z.
Lemma allowance_post G c c' F d u : stackNeed c'=stackNeed c -> SPost G F d u -> CallAllowance G c d -> CallAllowance G c' u.
Proof. intros Context Post Space; unfold CallAllowance in *; rewrite Context,(sp_stack Post); exact Space. Qed.
Lemma allowance_call_room G c d : CallAllowance G c d -> CallRoom G d.
Proof. unfold CallAllowance,CallRoom; intro Space; pose proof (U_range (regs d RSP)); lia. Qed.
Lemma unchecked_stack_value c stacks f F : frameUnchecked c stacks f F=true -> stackOf stacks f=F.
Proof.
  unfold frameUnchecked; rewrite andb_true_iff; intros [_ Find].
  unfold optionNatEq in Find; unfold stackOf; destruct (treeFind (nameCode f) stacks) as [n|]; [apply Nat.eqb_eq,Find|discriminate].
Qed.
Theorem allowance_unchecked G caller callee stacks f fd d next : CallAllowance G caller d ->
  (stackOf stacks f<=stackNeed caller)%nat -> UncheckedSpace G callee stacks f fd (callState d next).
Proof.
  intros Space Need Framed Unchecked.
  pose proof (@unchecked_stack_value callee stacks f (functionFrame fd) Unchecked) as Value.
  rewrite Value in Need; rewrite call_stack,(@call_sp_unsigned G d (@allowance_call_room G caller d Space)).
  unfold CallAllowance in Space; lia.
Qed.
Print Assumptions allowance_unchecked.
End AguaLCallAllowance.
