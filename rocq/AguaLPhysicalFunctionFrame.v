(** The actual frameless selector discharges TmpFit and SlotFit. There is
    no blanket requirement that register-allocated locals occupy stack. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLActualTemps AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees
  AguaLCompileFunction AguaLTemporaryFit AguaLPhysicalEpilogue.
Import AguaLActualTemps AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees
  AguaLCompileFunction AguaLTemporaryFit AguaLPhysicalEpilogue.
Set Implicit Arguments.
Module AguaLPhysicalFunctionFrame.
Theorem physical_function_slots c fd : localsCount c=AguaL.nlocals fd -> allocation c=functionAllocation fd ->
  SlotFit c (physicalFunctionFrame fd).
Proof.
  intros NL Alloc x X None; unfold physicalFunctionFrame; destruct (frameless fd) eqn:Frame.
  - destruct (@frameless_locals fd Frame x ltac:(rewrite <-NL; exact X)) as [r Present]; rewrite Alloc,Present in None; discriminate.
  - unfold functionFrame; rewrite NL in X; lia.
Qed.
Theorem physical_function_temporaries c fd : localsCount c=AguaL.nlocals fd -> allocation c=functionAllocation fd ->
  resultCount c=statementResults (AguaL.body fd) ->
  TmpFit (localsCount c) (physicalFunctionFrame fd) 0 (tempsS (allocation c) (resultCount c) (AguaL.body fd)).
Proof.
  intros NL Alloc Results; rewrite NL,Alloc,Results; unfold physicalFunctionFrame; destruct (frameless fd) eqn:Frame.
  - left; unfold frameless in Frame; apply andb_true_iff in Frame; apply Nat.eqb_eq; exact (proj2 Frame).
  - right; unfold functionFrame; lia.
Qed.
Print Assumptions physical_function_slots.
Print Assumptions physical_function_temporaries.
End AguaLPhysicalFunctionFrame.
