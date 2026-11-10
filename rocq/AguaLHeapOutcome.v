(** Transport the actual machine's complete external return contract along
    the proved WF execution relation, preserving full source heaps. *)
From ConLeche Require Import X64 AguaLPhysicalLayout AguaLTrampolineExit AguaLHeapRestriction AguaLHeapRepresentation.
Import X64 AguaLPhysicalLayout AguaLTrampolineExit AguaLHeapRestriction AguaLHeapRepresentation.
Set Implicit Arguments.
Module AguaLHeapOutcome.
Theorem heap_returned G sp original target r s state : RunEq (layoutTable G) r s ->
  ReturnedAt G sp original target r state -> ReturnedAt G sp original target s state.
Proof.
  intros Eq [PC Return]; split; [exact PC|].
  destruct Return; constructor; try assumption; eapply heap_program_outcome; eassumption.
Qed.
Theorem heap_eventually_returned executable G sp original target r s state : RunEq (layoutTable G) r s ->
  Eventually executable (ReturnedAt G sp original target r) state ->
  Eventually executable (ReturnedAt G sp original target s) state.
Proof. intros Eq Run; eapply eventually_weaken; [intros out Return; eapply heap_returned; eassumption|exact Run]. Qed.
Print Assumptions heap_eventually_returned.
End AguaLHeapOutcome.
