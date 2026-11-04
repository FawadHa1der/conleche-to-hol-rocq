(** A loop preserves physical bases and the caller frame while consuming
    fuel monotonically. Data blocks preserve the counter exactly; the
    actual positive burnFuel instruction decreases it by one. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLCompilerFuel AguaLStableBases AguaLReservedFrameRegisters AguaLSteadyRegisters AguaLMemoryFuel.
Import X64Words X64 AguaLCompilerFuel AguaLStableBases AguaLReservedFrameRegisters AguaLSteadyRegisters AguaLMemoryFuel.
Set Implicit Arguments.
Module AguaLLoopRegisters.
Record LoopFrame d u : Prop := {
  loop_bases : StableBases d u;
  loop_caller : regs u RBP=regs d RBP;
  loop_fuel : (U (regs u R14)<=U (regs d R14))%Z
}.
Lemma loop_frame_refl d : LoopFrame d d.
Proof. constructor; [constructor| |]; reflexivity. Qed.
Theorem steady_loop_frame c d u : ControlAllocation c -> Steady c d u -> LoopFrame d u.
Proof.
  intros Control Steady; pose proof (steady_control Steady Control) as S; constructor;
    [exact (steady_bases Steady)|exact (stable_caller S)|rewrite (stable_fuel S); lia].
Qed.
Theorem loop_frame_trans d u v : LoopFrame d u -> LoopFrame u v -> LoopFrame d v.
Proof.
  intros A B; constructor.
  - constructor; [rewrite (stable_stack (loop_bases B)),(stable_stack (loop_bases A))|
      rewrite (stable_table (loop_bases B)),(stable_table (loop_bases A))]; reflexivity.
  - rewrite (loop_caller B),(loop_caller A); reflexivity.
  - pose proof (loop_fuel A); pose proof (loop_fuel B); lia.
Qed.
Theorem burned_loop_frame d : (0<U (regs d R14))%Z -> LoopFrame d (burned d).
Proof. intro Positive; constructor; [apply burned_bases|apply burned_frame; discriminate|rewrite burned_positive_value by exact Positive; lia]. Qed.
Print Assumptions burned_loop_frame.
End AguaLLoopRegisters.
