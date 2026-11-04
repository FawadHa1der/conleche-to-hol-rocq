(** The external caller invariant is preserved by real CALL pushes and by
    every compiled function post, including errors. No callee semantics is
    hidden in this invariant: it consists of eight words and one register. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CallHoare X64FullFrame
  AguaLPhysicalLayout AguaLPhysicalCallPush AguaLEntryCallPush AguaLProtectedMemory AguaLStatementPost
  AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineEntering.
Import X64Words X64 X64CallHoare X64FullFrame
  AguaLPhysicalLayout AguaLPhysicalCallPush AguaLEntryCallPush AguaLProtectedMemory AguaLStatementPost
  AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineEntering.
Set Implicit Arguments.
Module AguaLTrampolineCaller.
Local Opaque callState.
Record CallerSaved G sp original target d : Prop := {
  caller_words : TrampolineSaved G sp original target (dmem d);
  caller_base : regs d RBP=address (sp-24)
}.
Lemma entered_caller_saved G fd vs sp original target m d : Entered G fd vs sp original target m d ->
  CallerSaved G sp original target d.
Proof. intro E; constructor; [exact (entered_saved E)|exact (entered_base E)]. Qed.
Lemma caller_saved_frame G sp original target d u : dmem u=dmem d -> regs u RBP=regs d RBP ->
  CallerSaved G sp original target d -> CallerSaved G sp original target u.
Proof. intros Memory BP [Words Base]; constructor; [rewrite Memory; exact Words|rewrite BP; exact Base]. Qed.
Theorem caller_saved_post G vs sp original target top d u : TrampolineInput G vs sp target original ->
  (top<=stackHigh G)%nat -> GPost G top d u -> CallerSaved G sp original target d -> CallerSaved G sp original target u.
Proof.
  intros Input Top Post Saved; constructor.
  - eapply trampoline_saved_preserved; [exact (gp_memory Post)|exact Top|exact (input_external_stack Input)|
      exact (input_external_saves Input)| |exact (input_save_fit Input)|exact (caller_words Saved)].
    pose proof (input_stack_fit Input); pose proof (input_stack_room Input); lia.
  - rewrite (gp_caller Post); exact (caller_base Saved).
Qed.
Lemma entry_call_post G d next : U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat ->
  GPost G (stackHigh G) d (callState d next).
Proof.
  intros SP Room; constructor; [apply call_register; discriminate|].
  eapply pres_of_frame; [apply call_keeps|apply call_effects|].
  intros q Q; unfold WritableAddress,Writable; left; eapply entry_call_region; eassumption.
Qed.
Theorem caller_saved_call G vs sp original target d next : TrampolineInput G vs sp target original ->
  U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat ->
  CallerSaved G sp original target d -> CallerSaved G sp original target (callState d next).
Proof.
  intros Input SP Room Saved; eapply caller_saved_post with (top:=stackHigh G); [exact Input|lia|apply entry_call_post; eassumption|exact Saved].
Qed.
Lemma entry_call_top G d next : U (regs d RSP)=Z.of_nat (stackHigh G) -> (stackLow G+8<=stackHigh G)%nat ->
  (frameTop (callState d next) 0<=stackHigh G)%nat.
Proof.
  intros SP Room; unfold frameTop; rewrite call_stack,(@call_sp_unsigned G d (@entry_call_room G d SP Room)),SP; lia.
Qed.
Theorem caller_saved_return G vs sp original target F d u : TrampolineInput G vs sp target original ->
  (frameTop d F<=stackHigh G)%nat -> TPost G F d u -> CallerSaved G sp original target d -> CallerSaved G sp original target u.
Proof.
  intros Input Top Post Saved; eapply caller_saved_post; [exact Input|exact Top| |exact Saved].
  constructor; [exact (tp_caller Post)|exact (tp_memory Post)].
Qed.
Print Assumptions caller_saved_post.
Print Assumptions caller_saved_call.
End AguaLTrampolineCaller.
