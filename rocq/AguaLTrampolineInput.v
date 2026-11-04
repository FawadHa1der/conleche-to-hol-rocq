(** Concrete external preconditions of pinned compile_correct_frame: mapped
    caller stack and save area, their separation from the language layout,
    input table words, and the original return address. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryArgumentLayout AguaLTrampolineSaved AguaLExternalMemory.
Import X64Words X64 X64MemoryOwnership AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryArgumentLayout AguaLTrampolineSaved AguaLExternalMemory.
Set Implicit Arguments.
Module AguaLTrampolineInput.
Record TrampolineInput G vs sp target d : Prop := {
  input_table : U (regs d RDI)=Z.of_nat (tableAddress G);
  input_stack : U (regs d RSP)=Z.of_nat sp;
  input_stack_room : (24<=sp)%nat;
  input_stack_fit : (Z.of_nat (sp+8)<wordModulus)%Z;
  input_caller : forall x,(sp-24<=x<sp+8)%nat -> Owned (dmem d) (address x) /\
    ~InStack G x /\ ~InArrays G x /\ ~InTable G x;
  input_save : forall x,(tableEnd G<=x<tableEnd G+32)%nat -> Owned (dmem d) (address x) /\
    ~InStack G x /\ ~InArrays G x /\ (x<sp-24 \/ sp+8<=x)%nat;
  input_save_fit : (Z.of_nat (tableEnd G+32)<wordModulus)%Z;
  input_top : load 8 (dmem d) (address (tableAddress G))=Some (U (address (stackHigh G)));
  input_args : WordsAt (dmem d) (argumentStart G) vs;
  input_count : List.length vs=entryArguments G;
  input_return : load 8 (dmem d) (address sp)=Some (U target)
}.
Lemma disjoint_intervals a n b m : (0<n)%nat -> (0<m)%nat ->
  (forall x,(a<=x<a+n)%nat -> (x<b \/ b+m<=x)%nat) -> (a+n<=b \/ b+m<=a)%nat.
Proof.
  intros N M Separate; destruct (Nat.le_gt_cases (a+n) b) as [Left|NotLeft]; [now left|].
  destruct (Nat.le_gt_cases (b+m) a) as [Right|NotRight]; [now right|].
  specialize (Separate (Nat.max a b) ltac:(lia)); lia.
Qed.
Theorem input_save_separation G vs sp target d : TrampolineInput G vs sp target d ->
  (tableEnd G+32<=sp-24 \/ sp+8<=tableEnd G)%nat.
Proof.
  intro Input; pose proof (input_stack_room Input) as Room.
  replace (sp+8)%nat with (sp-24+32)%nat by lia; apply disjoint_intervals; [lia|lia|].
  intros x X; destruct (input_save Input (x:=x) X) as [_ [_ [_ Separate]]]; lia.
Qed.
Theorem input_external_stack G vs sp target d : TrampolineInput G vs sp target d -> ExternalBlock G (sp-24)%nat 32.
Proof.
  intros Input x Bounds; pose proof (input_stack_room Input); exact (proj2 (input_caller Input (x:=x) ltac:(lia))).
Qed.
Theorem input_external_saves G vs sp target d : TrampolineInput G vs sp target d -> ExternalBlock G (tableEnd G) 32.
Proof.
  intro Input; apply save_area_external; intros x X; destruct (input_save Input (x:=x) X) as [_ [Stack [Arrays _]]]; auto.
Qed.
Theorem input_save_owned G vs sp target d j : TrampolineInput G vs sp target d -> (j<4)%nat ->
  exists old,load 8 (dmem d) (address (tableEnd G+8*j))=Some old.
Proof.
  intros Input J; apply load_owned; intros b B; rewrite address_offset; apply (proj1 (input_save Input (x:=(tableEnd G+8*j+b)%nat) ltac:(lia))).
Qed.
Print Assumptions input_save_separation.
End AguaLTrampolineInput.
