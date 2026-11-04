(** The computed scratch pool cannot overwrite any source operand. This
    structural fact derives register-safety obligations from allocation
    validity rather than reasserting them for each expression. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64 X64Frames AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLCompileContext AguaLGenObserve AguaLCommandRegisters AguaLAllocationFacts.
Import ListNotations X64 X64Frames AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLCompileContext AguaLGenObserve AguaLCommandRegisters AguaLAllocationFacts.
Set Implicit Arguments.
Module AguaLAllocationObservations.
Theorem allocation_observations c e A : ~A RSP -> ~A R15 ->
  (forall x r,lookupAlloc x (allocation c)=Some r -> ~A r) -> RegSafe (exprContext c) e A.
Proof.
  intros SP Table Alloc; induction e; cbn [RegSafe]; try (split; assumption); try assumption;
    intros o Op; cbn [leafOperand simpleOp] in Op.
  - inversion Op; exact I.
  - change (Some (RM (match lookupAlloc n (allocation c) with Some r=>Reg r|None=>Mem (slot RSP (8*BinInt.Z.of_nat n)%Z) end))=Some o) in Op.
    destruct (lookupAlloc n (allocation c)) as [r|] eqn:Find; inversion Op; subst o;
      [exact (Alloc n r Find)|split; [exact SP|exact I]].
  - inversion Op; subst o; split; [exact Table|exact I].
  - inversion Op; subst o; split; [exact Table|exact I].
  - inversion Op; subst o; split; [exact Table|exact I].
Qed.
Lemma allocated_pool_free c x r : AllocationGood c -> lookupAlloc x (allocation c)=Some r -> ~In r (pool c).
Proof.
  intros Good Alloc; apply allocated_not_pool with (x:=x); [exact Alloc| | |];
    pose proof (proj1 (@allocation_reserved c Good x r Alloc)) as Free;
    intro Eq; subst r; apply Free; unfold scratch; auto.
Qed.
Theorem pool_observations c e : AllocationGood c -> RegSafe (exprContext c) e (fun r=>In r (pool c)).
Proof.
  intro Good; apply allocation_observations.
  - intro Member; exact (proj1 (@pool_no_reserved c RSP Member) eq_refl).
  - intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl).
  - intros x r Alloc; eapply allocated_pool_free; eauto.
Qed.
Print Assumptions pool_observations.
End AguaLAllocationObservations.
