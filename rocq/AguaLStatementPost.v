(** Upstream SPost/GPost/TPost, including the protected caller memory omitted
    by purely local frame facts. All composition and burnFuel rules are proved. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLCompilerFuel AguaLStableBases AguaLLoopRegisters AguaLProtectedMemory.
Import X64Words X64 AguaLCompilerFuel AguaLStableBases AguaLLoopRegisters AguaLProtectedMemory.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLStatementPost.
Definition frameTop d F := Z.to_nat (U (regs d RSP))+8*F.
Record SPost G F d u : Prop := {
  sp_stack : regs u RSP=regs d RSP;
  sp_caller : regs u RBP=regs d RBP;
  sp_table : regs u R15=regs d R15;
  sp_fuel : (U (regs u R14)<=U (regs d R14))%Z;
  sp_memory : Pres G (frameTop d F) (dmem d) (dmem u)
}.
Record GPost G top d u : Prop := {
  gp_caller : regs u RBP=regs d RBP;
  gp_memory : Pres G top (dmem d) (dmem u)
}.
Record TPost G F d u : Prop := {
  tp_stack : Z.to_nat (U (regs u RSP))=frameTop d F+8;
  tp_caller : regs u RBP=regs d RBP;
  tp_table : regs u R15=regs d R15;
  tp_fuel : (U (regs u R14)<=U (regs d R14))%Z;
  tp_memory : Pres G (frameTop d F) (dmem d) (dmem u)
}.
Lemma spost_refl G F d : SPost G F d d.
Proof. constructor; try reflexivity; apply pres_refl. Qed.
Lemma spost_top G F d u : SPost G F d u -> frameTop u F=frameTop d F.
Proof. intro S; unfold frameTop; now rewrite (sp_stack S). Qed.
Theorem spost_trans G F d u v : SPost G F d u -> SPost G F u v -> SPost G F d v.
Proof.
  intros P Q; constructor.
  - rewrite (sp_stack Q),(sp_stack P); reflexivity.
  - rewrite (sp_caller Q),(sp_caller P); reflexivity.
  - rewrite (sp_table Q),(sp_table P); reflexivity.
  - pose proof (sp_fuel P); pose proof (sp_fuel Q); lia.
  - eapply pres_trans; [exact (sp_memory P)|pose proof (sp_memory Q) as M; now rewrite (spost_top P) in M].
Qed.
Lemma spost_gpost G F d u : SPost G F d u -> GPost G (frameTop d F) d u.
Proof. intro P; constructor; [exact (sp_caller P)|exact (sp_memory P)]. Qed.
Lemma gpost_refl G top d : GPost G top d d.
Proof. constructor; [reflexivity|apply pres_refl]. Qed.
Lemma gpost_trans G top d u v : GPost G top d u -> GPost G top u v -> GPost G top d v.
Proof. intros P Q; constructor; [rewrite (gp_caller Q),(gp_caller P); reflexivity|eapply pres_trans; [exact (gp_memory P)|exact (gp_memory Q)]]. Qed.
Lemma gpost_mono G top top' d u : GPost G top d u -> top<=top' -> GPost G top' d u.
Proof. intros P B; constructor; [exact (gp_caller P)|eapply pres_mono; [exact (gp_memory P)|exact B]]. Qed.
Theorem spost_trans_g G F d u v : SPost G F d u -> GPost G (frameTop u F) u v -> GPost G (frameTop d F) d v.
Proof.
  intros P Q; rewrite (spost_top P) in Q; eapply gpost_trans; [apply spost_gpost,P|exact Q].
Qed.
Theorem spost_trans_t G F d u v : SPost G F d u -> TPost G F u v -> TPost G F d v.
Proof.
  intros P Q; constructor.
  - rewrite (tp_stack Q),(spost_top P); reflexivity.
  - rewrite (tp_caller Q),(sp_caller P); reflexivity.
  - rewrite (tp_table Q),(sp_table P); reflexivity.
  - pose proof (sp_fuel P); pose proof (tp_fuel Q); lia.
  - eapply pres_trans; [exact (sp_memory P)|pose proof (tp_memory Q) as M; now rewrite (spost_top P) in M].
Qed.
Lemma loop_frame_spost G F d u : LoopFrame d u -> Pres G (frameTop d F) (dmem d) (dmem u) -> SPost G F d u.
Proof. intros L M; constructor; [exact (stable_stack (loop_bases L))|exact (loop_caller L)|exact (stable_table (loop_bases L))|exact (loop_fuel L)|exact M]. Qed.
Theorem burned_spost G F d : (0<U (regs d R14))%Z -> SPost G F d (burned d).
Proof. intro Pos; apply loop_frame_spost; [apply burned_loop_frame,Pos|apply pres_refl]. Qed.
Print Assumptions spost_trans_t.
Print Assumptions burned_spost.
End AguaLStatementPost.
