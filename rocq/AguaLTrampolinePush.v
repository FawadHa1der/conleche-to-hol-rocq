(** The three real external-stack PUSH instructions and their exact states.
    Future slots only need to be mapped before the prefix: each actual
    byte store preserves their ownership. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CallHoare X64StackHoare X64MemoryOwnership
  AguaLGenContract AguaLPhysicalLayout AguaLStackOwnership.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CallHoare X64StackHoare X64MemoryOwnership
  AguaLGenContract AguaLPhysicalLayout AguaLStackOwnership.
Set Implicit Arguments.
Module AguaLTrampolinePush.
Definition pushCode := [Instruction (Push (RM (Reg RBP)));Instruction (Push (RM (Reg R14)));Instruction (Push (RM (Reg RDI)))].
Definition pushOne d := callState d (regs d RBP).
Definition pushTwo d := callState (pushOne d) (regs d R14).
Definition pushedState d := callState (pushTwo d) (regs d RDI).
Definition PushOwned d := (exists v,load 8 (dmem d) (callSP d)=Some v) /\
  (exists v,load 8 (dmem d) (callSP (pushOne d))=Some v) /\
  (exists v,load 8 (dmem d) (callSP (pushTwo d))=Some v).
Theorem push_correct d : PushOwned d -> Triple pushCode (fun u=>u=d) (fun u=>u=pushedState d).
Proof.
  intros [O0 [O1 O2]]; unfold pushCode; change (Triple ([Instruction (Push (RM (Reg RBP)))]++
    [Instruction (Push (RM (Reg R14)));Instruction (Push (RM (Reg RDI)))]) (fun u=>u=d) (fun u=>u=pushedState d)).
  eapply triple_bind; [apply push_instruction; [reflexivity|exact O0]|]. intros u ->.
  change (Triple ([Instruction (Push (RM (Reg R14)))]++[Instruction (Push (RM (Reg RDI)))])
    (fun u=>u=pushOne d) (fun u=>u=pushedState d)).
  eapply triple_bind; [apply push_instruction with (v:=regs d R14); [reflexivity|]|].
  - eapply ownership_load; [apply store_ownership|exact O1].
  - intros u ->; apply push_instruction with (v:=regs d RDI); [reflexivity|].
    eapply ownership_load; [apply store_ownership|]. eapply ownership_load; [apply store_ownership|exact O2].
Qed.
Lemma push_stack_unsigned d v : (8<=U (regs d RSP))%Z -> U (regs (callState d v) RSP)=(U (regs d RSP)-8)%Z.
Proof. intro Room; rewrite call_stack; unfold callSP; apply subtract_small; lia. Qed.
Lemma call_sp_address d sp : U (regs d RSP)=Z.of_nat sp -> (8<=sp)%nat -> callSP d=address (sp-8).
Proof.
  intros SP Room; change (W (U (regs d RSP)-8)=W (Z.of_nat (sp-8))). rewrite SP,Nat2Z.inj_sub by exact Room; reflexivity.
Qed.
Theorem push_coordinates d sp : U (regs d RSP)=Z.of_nat sp -> (24<=sp)%nat ->
  callSP d=address (sp-8) /\ callSP (pushOne d)=address (sp-16) /\ callSP (pushTwo d)=address (sp-24) /\
  U (regs (pushedState d) RSP)=(Z.of_nat sp-24)%Z.
Proof.
  intros SP Room; assert (One:U (regs (pushOne d) RSP)=(Z.of_nat sp-8)%Z).
  { unfold pushOne; rewrite push_stack_unsigned by lia; rewrite SP; reflexivity. }
  assert (Two:U (regs (pushTwo d) RSP)=(Z.of_nat sp-16)%Z).
  { unfold pushTwo; rewrite push_stack_unsigned by lia; rewrite One; lia. }
  split; [apply call_sp_address; [exact SP|lia]|split; [|split]].
  - replace (sp-16)%nat with (sp-8-8)%nat by lia; apply call_sp_address; [rewrite Nat2Z.inj_sub by lia; exact One|lia].
  - replace (sp-24)%nat with (sp-16-8)%nat by lia; apply call_sp_address; [rewrite Nat2Z.inj_sub by lia; exact Two|lia].
  - unfold pushedState; rewrite push_stack_unsigned by lia; rewrite Two; lia.
Qed.
Print Assumptions push_correct.
Print Assumptions push_coordinates.
End AguaLTrampolinePush.
