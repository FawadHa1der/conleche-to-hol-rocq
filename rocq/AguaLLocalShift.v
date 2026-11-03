(** Constant-shift assignment shortcuts use the actual hardware count mask. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame X64CompilerBin
  AguaLOperands AguaLCompilerShift AguaLGenPrimitive AguaLCompileContext AguaLLocalTarget.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame X64CompilerBin
  AguaLOperands AguaLCompilerShift AguaLGenPrimitive AguaLCompileContext AguaLLocalTarget.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLLocalShift.
Theorem localShift_correct c x r left d old count : lookupAlloc x (allocation c)=Some r -> localValue c x d old ->
  Triple [Instruction (shiftTo left r (U count mod 64))] (fun t=>t=d)
    (fun t=>LocalStoreResult c x d (evalBin (if left then BShl else BShr) old count) t).
Proof.
  intros Alloc Value; unfold localValue,localRM in Value; rewrite Alloc in Value; cbn [operandValue] in Value.
  inversion Value; subst old; eapply triple_weaken; [intros t Eq; exact Eq| |apply shiftTo_correct].
  intros t V; rewrite shifted_mod in V; apply local_register_result with (r:=r); [exact Alloc|destruct left; exact V].
Qed.
End AguaLLocalShift.
