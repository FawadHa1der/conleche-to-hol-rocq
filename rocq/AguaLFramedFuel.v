(** Both real fuel-decrement exits have physical posts. The zero case may
    wrap R14, so it exposes GPost; only the positive case exposes SPost. *)
From Stdlib Require Import Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64BranchHoare AguaL AguaLCompileContext AguaLCompileValues
  AguaLCompilerFuel AguaLFuelCommand AguaLMemoryFuel AguaLCompilerState AguaLPhysicalMemory AguaLPhysicalRelative AguaLPhysicalFrame
  AguaLFramedState AguaLStatementPost AguaLProtectedMemory AguaLStableBases.
Import X64Words X64 X64Layout X64Hoare X64BranchHoare AguaLCompileContext AguaLCompileValues
  AguaLCompilerFuel AguaLFuelCommand AguaLMemoryFuel AguaLCompilerState AguaLPhysicalMemory AguaLPhysicalRelative AguaLPhysicalFrame
  AguaLFramedState AguaLStatementPost AguaLProtectedMemory AguaLStableBases.
Set Implicit Arguments.
Module AguaLFramedFuel.
Theorem framed_burned G c l d F budget : FramedState G c l d F budget -> (0<U (regs d R14))%Z ->
  FramedState G c l (burned d) F budget.
Proof.
  intros Frame Pos; eapply framed_after with (c:=c) (l:=l) (d:=d);
    [repeat split; reflexivity|exact Frame| |rewrite burned_memory; exact (framed_memory Frame)|apply burned_spost,Pos].
  constructor.
  - apply stack_burned; [exact (framed_control Frame)|exact (compiler_stack (framed_compiler Frame))].
  - pose proof (compiler_relative (framed_compiler Frame)) as Relative.
    unfold AguaLWFPool.AguaLWFPool.RelativeTable in *.
    destruct (AguaLTable.AguaLTable.tbl (AguaLPhysicalLayout.AguaLPhysicalLayout.layoutTable G)) as [[a off]|];
      [rewrite (stable_descriptor _ (burned_bases d)); exact Relative|exact I].
  - exact (compiler_flow (framed_compiler Frame)).
Qed.
Theorem burned_gpost G top d : GPost G top d (burned d).
Proof. constructor; [apply burned_frame; discriminate|apply pres_refl]. Qed.
Theorem burnFuel_zero_post G top d : U (regs d R14)=0%Z ->
  BranchTriple AguaLCompileValues.burnFuel "ca_exhausted"%string true (fun u=>u=d) (GPost G top d).
Proof.
  intros Zero prog h k u K Code Eq Next; subst u; eapply burnFuel_correct; [exact Code|].
  rewrite Zero; cbn [Z.eqb]; apply Next,burned_gpost.
Qed.
Print Assumptions framed_burned.
Print Assumptions burnFuel_zero_post.
End AguaLFramedFuel.
