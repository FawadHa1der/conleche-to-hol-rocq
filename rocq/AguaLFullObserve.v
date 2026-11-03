(** Source observations survive mixed register-pool and stack-temporary
    effects. This is the common invariant for optimized/fallback conditions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame AguaL
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLExprFacts AguaLGenObserve.
Import X64Words X64 X64Frames X64RegFrame X64FullFrame
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLExprFacts AguaLGenObserve.
Set Implicit Arguments.
Module AguaLFullObserve.
Lemma leafSafe_regFrame ctx d t e A B : RegFrame A d t -> LeafFree ctx e A ->
  LeafSafe ctx d e B -> LeafSafe ctx t e B.
Proof.
  intros F R S o O; specialize (R o O); specialize (S o O).
  destruct o as [[r|a]|z]; cbn [OperandFree Protected] in *; auto.
  destruct S as [Stable Mem]; split; [exact Stable|]. rewrite (addr_regFrame F R); exact Mem.
Qed.
Lemma byteSafe_regFrame ctx w l d t a A B : RegFrame A d t -> ~A R15 ->
  ByteSafe ctx w l d a B -> ByteSafe ctx w l t a B.
Proof. intros F T; unfold ByteSafe; rewrite !(descriptor_regFrame _ F T); auto. Qed.
Lemma wordSafe_regFrame ctx w l d t a A B : RegFrame A d t -> ~A R15 ->
  WordSafe ctx w l d a B -> WordSafe ctx w l t a B.
Proof. intros F T; unfold WordSafe; rewrite !(descriptor_regFrame _ F T); auto. Qed.
Lemma romSafe_regFrame ctx d t xs A B : RegFrame A d t -> ~A R15 ->
  RomSafe ctx d xs B -> RomSafe ctx t xs B.
Proof. intros F T; unfold RomSafe; rewrite (descriptor_regFrame _ F T); auto. Qed.
Lemma sourceSafe_regFrame ctx w l d t s A B : RegFrame A d t -> ~A R15 ->
  SourceSafe ctx w l d s B -> SourceSafe ctx w l t s B.
Proof. destruct s; [apply byteSafe_regFrame|apply romSafe_regFrame]. Qed.
Lemma selectedSafe_regFrame ctx w l d t a e A B : RegFrame A d t -> ~A R15 ->
  SelectedSafe ctx w l d a e B -> SelectedSafe ctx w l t a e B.
Proof. intros F T; unfold SelectedSafe; destruct (AguaL.evalE e l); [apply (wordSafe_regFrame F T)|auto]. Qed.
Theorem safe_regFrame ctx w l e d t A B : RegFrame A d t -> ~A R15 -> RegSafe ctx e A ->
  Safe ctx w l d e B -> Safe ctx w l t e B.
Proof.
  revert d t A B; induction e; intros d t A B F T R S; cbn [Safe RegSafe] in *;
    try (eapply leafSafe_regFrame; eauto);
    intuition (eauto using byteSafe_regFrame,wordSafe_regFrame,romSafe_regFrame,sourceSafe_regFrame,selectedSafe_regFrame).
Qed.
Theorem facts_fullFrame ctx w l e d t A B : FullFrame A B d t -> ~A R15 ->
  RegSafe ctx e A -> Facts ctx w l d e -> Safe ctx w l d e B -> Facts ctx w l t e.
Proof.
  intros F T R H S; pose proof (full_register_part F) as RF; pose proof (full_memory_part F) as MF.
  eapply facts_frame; [eapply facts_regFrame; [exact RF|exact T|exact R|exact H]|
    eapply safe_regFrame; [exact RF|exact T|exact R|exact S]|exact MF].
Qed.
Theorem safe_fullFrame ctx w l e d t A B M : FullFrame A B d t -> ~A R15 ->
  RegSafe ctx e A -> Safe ctx w l d e M -> Safe ctx w l t e M.
Proof.
  intros F T R S; eapply safe_frame; [eapply safe_regFrame;
    [exact (full_register_part F)|exact T|exact R|exact S]|exact (full_memory_part F)].
Qed.
Print Assumptions facts_fullFrame.
End AguaLFullObserve.
