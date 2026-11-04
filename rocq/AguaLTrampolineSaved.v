(** Concrete saved words, rather than a callee simulation certificate.
    The function compiler's Pres postcondition protects all eight words. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLPhysicalLayout AguaLProtectedMemory AguaLExternalMemory.
Import ListNotations X64Words X64 AguaLPhysicalLayout AguaLProtectedMemory AguaLExternalMemory.
Set Implicit Arguments.
Module AguaLTrampolineSaved.
Definition stackSaves G original target := [address (tableAddress G);regs original R14;regs original RBP;target].
Definition tableSaves original := [regs original R15;regs original RBX;regs original R12;regs original R13].
Definition WordsAt m base values := forall j,(j<List.length values)%nat ->
  load 8 m (address (base+8*j))=Some (U (nth j values (W 0))).
Record TrampolineSaved G sp original target m : Prop := {
  saved_stack : WordsAt m (sp-24)%nat (stackSaves G original target);
  saved_table : WordsAt m (tableEnd G) (tableSaves original)
}.
Theorem words_at_preserved G top m m' base values : Pres G top m m' -> (top<=stackHigh G)%nat ->
  ExternalBlock G base (8*List.length values) -> (Z.of_nat (base+8*List.length values)<wordModulus)%Z ->
  WordsAt m base values -> WordsAt m' base values.
Proof.
  intros Pres Top Block Fit Words j J; rewrite (@external_load_preserved G top m m' base (8*List.length values) (8*j)) by (try assumption; lia).
  apply Words,J.
Qed.
Theorem trampoline_saved_preserved G top m m' sp original target : Pres G top m m' -> (top<=stackHigh G)%nat ->
  ExternalBlock G (sp-24)%nat 32 -> ExternalBlock G (tableEnd G) 32 ->
  (Z.of_nat (sp-24+32)<wordModulus)%Z -> (Z.of_nat (tableEnd G+32)<wordModulus)%Z ->
  TrampolineSaved G sp original target m -> TrampolineSaved G sp original target m'.
Proof.
  intros Pres Top Stack Table StackFit TableFit Saves; constructor.
  - eapply words_at_preserved; [exact Pres|exact Top|exact Stack|exact StackFit|exact (saved_stack Saves)].
  - eapply words_at_preserved; [exact Pres|exact Top|exact Table|exact TableFit|exact (saved_table Saves)].
Qed.
Print Assumptions trampoline_saved_preserved.
End AguaLTrampolineSaved.
