(** The trampoline's concrete fuel decrement preserves prepared arguments,
    represented memory and caller saves. A positive counter is strictly
    below the source fuel after this first decrement. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLAllocatedParameters AguaLCompilerFuel
  AguaLPhysicalLayout AguaLEntryIncomingABI AguaLTrampolineCaller AguaLTrampolineEntering.
Import ListNotations X64Words X64 AguaLCompileContext AguaLAllocatedParameters AguaLCompilerFuel
  AguaLPhysicalLayout AguaLEntryIncomingABI AguaLTrampolineCaller AguaLTrampolineEntering.
Set Implicit Arguments.
Module AguaLTrampolineBurn.
Theorem burned_entry_args G fd vs d : EntryArgsReady G fd vs d -> EntryArgsReady G fd vs (burned d).
Proof.
  unfold EntryArgsReady; destruct (AguaL.nparams fd<=?List.length argRegs)%nat.
  - intros Args j r At; rewrite burned_frame; [apply Args,At|].
    destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r At) as [_ Original].
    pose proof (nth_error_In _ _ Original) as Member; cbn [argRegs In] in Member; intuition congruence.
  - intros [Pointer Values]; split; [rewrite burned_frame by discriminate; exact Pointer|exact Values].
Qed.
Lemma burned_caller_saved G sp original target d : CallerSaved G sp original target d -> CallerSaved G sp original target (burned d).
Proof. intro Saved; eapply caller_saved_frame with (d:=d); [apply burned_memory|apply burned_frame; discriminate|exact Saved]. Qed.
Theorem entered_burned_fuel G fd vs sp original target m d fuel : Entered G fd vs sp original target m d ->
  (U (regs original RSI)<=Z.of_nat fuel)%Z -> (0<U (regs d R14))%Z ->
  (U (regs (burned d) R14)<Z.of_nat fuel)%Z.
Proof. intros Entry Fuel Positive; rewrite burned_positive_value by exact Positive; rewrite (entered_fuel Entry); lia. Qed.
Lemma entered_table_value G fd vs sp original target m d : LayoutOk G -> Entered G fd vs sp original target m d ->
  U (regs d R15)=Z.of_nat (tableAddress G).
Proof.
  intros L Entry; rewrite (entered_table Entry); apply address_value; pose proof (layout_table_end L).
  unfold tableEnd,globalStart,resultStart,descriptorEnd in *; lia.
Qed.
Lemma entered_stack_value G fd vs sp original target m d : LayoutOk G -> Entered G fd vs sp original target m d ->
  U (regs d RSP)=Z.of_nat (stackHigh G).
Proof. intros L Entry; rewrite (entered_stack Entry); apply address_value,(layout_stack_end L). Qed.
Print Assumptions burned_entry_args.
Print Assumptions entered_burned_fuel.
End AguaLTrampolineBurn.
