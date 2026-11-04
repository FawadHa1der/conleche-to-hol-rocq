(** Concrete saved-memory interpretation supplies every load used by the
    actual finish epilogue, and returns all six callee-saved registers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ReturnHoare AguaLCompilerLeaf AguaLCompileProgram
  AguaLPhysicalLayout AguaLEntryArgumentLayout AguaLTrampolineSaved AguaLTrampolineFinish.
Import ListNotations X64Words X64 X64ReturnHoare AguaLCompilerLeaf AguaLCompileProgram
  AguaLPhysicalLayout AguaLEntryArgumentLayout AguaLTrampolineSaved AguaLTrampolineFinish.
Set Implicit Arguments.
Module AguaLProtectedFinish.
Lemma add_address_eight x : add (address x) (W 8)=address (x+8).
Proof.
  unfold add,address; rewrite !U_W,W_add_mod; rewrite Z.add_comm,W_add_mod,Z.add_comm,Nat2Z.inj_add; reflexivity.
Qed.
Lemma finish_table_slot G np d i : np=entryArguments G ->
  addr (finishTable d (address (tableAddress G))) (slot R15 (saveOffset (layoutTable G) np+8*Z.of_nat i))=
  address (tableEnd G+8*i).
Proof.
  intro Count; change (W (U (address (tableAddress G))+(saveOffset (layoutTable G) np+8*Z.of_nat i)+0)=address (tableEnd G+8*i)).
  rewrite Z.add_0_r; unfold address; rewrite U_W,W_add_mod,Nat2Z.inj_add,Nat2Z.inj_mul.
  pose proof (@save_table_end G np Count); cbn [Z.of_nat]; f_equal; lia.
Qed.
Theorem protected_finish G np sp original target d : np=entryArguments G ->
  regs d RBP=address (sp-24) -> TrampolineSaved G sp original target (dmem d) ->
  ReturnTriple (finishCode (layoutTable G) np) target (fun u=>u=d)
    (fun u=>u=finishState d (address (tableAddress G)) (regs original R15) (regs original RBX)
      (regs original R12) (regs original R13) (regs original R14) (regs original RBP)).
Proof.
  intros Count BP Saves; apply finish_correct.
  - rewrite BP; pose proof (saved_stack Saves (j:=0) ltac:(cbn; lia)) as Load; cbn [stackSaves nth Nat.mul] in Load; rewrite Nat.add_0_r in Load; exact Load.
  - rewrite BP,add_address_eight; exact (saved_stack Saves (j:=1) ltac:(cbn; lia)).
  - rewrite BP,!add_address_eight; replace (sp-24+8+8)%nat with (sp-24+8*2)%nat by lia; exact (saved_stack Saves (j:=2) ltac:(cbn; lia)).
  - rewrite BP,!add_address_eight; replace (sp-24+8+8+8)%nat with (sp-24+8*3)%nat by lia; exact (saved_stack Saves (j:=3) ltac:(cbn; lia)).
  - replace (saveOffset (layoutTable G) np) with (saveOffset (layoutTable G) np+8*Z.of_nat 0)%Z at 1 by ring.
    rewrite finish_table_slot by exact Count; exact (saved_table Saves (j:=0) ltac:(cbn; lia)).
  - change (load 8 (dmem d) (addr (finishTable d (address (tableAddress G))) (slot R15 (saveOffset (layoutTable G) np+8*Z.of_nat 1)))=Some (U (regs original RBX))).
    rewrite finish_table_slot by exact Count; exact (saved_table Saves (j:=1) ltac:(cbn; lia)).
  - change (load 8 (dmem d) (addr (finishTable d (address (tableAddress G))) (slot R15 (saveOffset (layoutTable G) np+8*Z.of_nat 2)))=Some (U (regs original R12))).
    rewrite finish_table_slot by exact Count; exact (saved_table Saves (j:=2) ltac:(cbn; lia)).
  - change (load 8 (dmem d) (addr (finishTable d (address (tableAddress G))) (slot R15 (saveOffset (layoutTable G) np+8*Z.of_nat 3)))=Some (U (regs original R13))).
    rewrite finish_table_slot by exact Count; exact (saved_table Saves (j:=3) ltac:(cbn; lia)).
Qed.
Theorem protected_finish_result G np sp original target d : np=entryArguments G -> (24<=sp)%nat ->
  regs d RBP=address (sp-24) -> TrampolineSaved G sp original target (dmem d) ->
  ReturnTriple (finishCode (layoutTable G) np) target (fun u=>u=d)
    (fun u=>dmem u=dmem d /\ regs u R15=regs original R15 /\ regs u RBX=regs original RBX /\
      regs u R12=regs original R12 /\ regs u R13=regs original R13 /\ regs u R14=regs original R14 /\
      regs u RBP=regs original RBP /\ regs u RAX=regs d RAX /\ regs u RDX=regs d RDX /\ regs u RSP=address (sp+8)).
Proof.
  intros Count Space BP Saves; eapply return_weaken; [intros u E; exact E| |eapply protected_finish; eassumption].
  intros u ->; pose proof (finish_values d (address (tableAddress G)) (regs original R15) (regs original RBX)
    (regs original R12) (regs original R13) (regs original R14) (regs original RBP)) as Values.
  rewrite BP,!add_address_eight in Values; replace (sp-24+8+8+8+8)%nat with (sp+8)%nat in Values by lia; exact Values.
Qed.
Print Assumptions protected_finish_result.
End AguaLProtectedFinish.
