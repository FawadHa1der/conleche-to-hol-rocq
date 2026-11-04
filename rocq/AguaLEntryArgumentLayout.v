(** Entry arguments occupy the end of the actual table. Layout separation
    puts the whole block either below the language stack or above it;
    no table/stack ordering is imposed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCompileProgram AguaLEntryArguments.
Import X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompileProgram AguaLEntryArguments.
Set Implicit Arguments.
Module AguaLEntryArgumentLayout.
Definition argumentStart G := (globalStart G+8*ng (layoutTable G))%nat.
Definition argumentAddress G i := (argumentStart G+8*i)%nat.
Lemma argument_start_offset G : Z.of_nat (argumentStart G)=(Z.of_nat (tableAddress G)+args (layoutTable G))%Z.
Proof.
  unfold argumentStart,globalStart,resultStart,descriptorEnd,args,globBase,resBase,romBase.
  repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; ring.
Qed.
Lemma argument_end G : (argumentStart G+8*entryArguments G)%nat=tableEnd G.
Proof. reflexivity. Qed.
Lemma save_table_end G np : np=entryArguments G ->
  (Z.of_nat (tableAddress G)+saveOffset (layoutTable G) np)%Z=Z.of_nat (tableEnd G).
Proof. intros ->; unfold saveOffset; rewrite <-argument_end,Nat2Z.inj_add,Nat2Z.inj_mul,argument_start_offset; cbn [Z.of_nat]; ring. Qed.
Lemma argument_in_table G x : (argumentStart G<=x<tableEnd G)%nat -> InTable G x.
Proof. unfold InTable,argumentStart,globalStart,resultStart,descriptorEnd; lia. Qed.
Lemma argument_start_value G : LayoutOk G -> U (address (argumentStart G))=Z.of_nat (argumentStart G).
Proof. intro L; apply address_value; pose proof (layout_table_end L); unfold tableEnd,argumentStart in *; lia. Qed.
Theorem argument_stack_disjoint G : LayoutOk G -> (0<entryArguments G)%nat -> (stackLow G<stackHigh G)%nat ->
  (stackHigh G<=argumentStart G \/ tableEnd G<=stackLow G)%nat.
Proof.
  intros L Positive Stack; destruct (Nat.le_gt_cases (stackHigh G) (argumentStart G)) as [Above|NotAbove]; [now left|].
  right; destruct (Nat.le_gt_cases (tableEnd G) (stackLow G)) as [Below|NotBelow]; [exact Below|].
  exfalso; eapply (layout_table_stack L (x:=Nat.max (argumentStart G) (stackLow G))).
  - apply argument_in_table; rewrite <-argument_end in *; lia.
  - unfold InStack; lia.
Qed.
Theorem entry_argument_geometry G d np F : LayoutOk G -> np=entryArguments G -> (0<np)%nat ->
  regs d RSI=address (argumentStart G) -> U (regs d RSP)=(Z.of_nat (stackHigh G)-8)%Z ->
  (Z.of_nat (stackLow G)+8+8*Z.of_nat F<=Z.of_nat (stackHigh G))%Z ->
  ((U (regs d RSP)<=U (regs d RSI))%Z \/
   (U (regs d RSI)+8*Z.of_nat np<=U (regs d RSP)-8*Z.of_nat F)%Z) /\
  (U (regs d RSI)+8*Z.of_nat np<=wordModulus)%Z.
Proof.
  intros L Count Positive Pointer SP Room; rewrite Pointer,argument_start_value by exact L; rewrite SP.
  pose proof (@argument_stack_disjoint G L ltac:(lia) ltac:(lia)) as [Above|Below];
    pose proof (layout_table_end L); rewrite <-argument_end in *; rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in *;
    subst np; split; try (left; lia); try (right; lia); lia.
Qed.
Print Assumptions entry_argument_geometry.
End AguaLEntryArgumentLayout.
