(** Retain the installed bytes above the checker through the checker
    return, PUSH and output CALL. This includes the PLT in executable
    memory and the relocated slots in writable memory. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CodeOverlay
  X64OutputSteps X64OutputFrame X64CallHoare X64PrintGuard X64OutputBoundary
  AguaLGenLea AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Memory X64CodeOverlay X64OutputSteps X64OutputFrame
  X64CallHoare X64PrintGuard X64OutputBoundary
  AguaLGenLea AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64Resident.

Definition Resident b (prior now : memory) :=
  forall a v, 2633170 <= a < 2642696 ->
    prior (site b a) = Some v -> now (site b a) = Some v.

Lemma resident_refl b m : Resident b m m.
Proof. intros a v Range Read. exact Read. Qed.

Lemma resident_trans b m n p :
  Resident b m n -> Resident b n p -> Resident b m p.
Proof.
  intros A B a v Range Read. exact (B a v Range (A a v Range Read)).
Qed.

Lemma resident_retained b prior m :
  0 <= b -> 2642696+b < wordModulus ->
  LoadedImage (extraImage b prior) m -> Resident b prior m.
Proof.
  intros Low High Loaded a v Range Read. apply Loaded. unfold extraImage.
  assert (Hit : selected b (site b a) = true).
  { unfold selected. rewrite site_value by lia.
    rewrite Bool.orb_true_iff, Bool.andb_true_iff, !Z.ltb_lt, Z.leb_le. lia. }
  now rewrite Hit.
Qed.

Lemma resident_store b m sp v :
  0 <= b -> 2642696 + b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  Resident b m (store 8 m (address sp) v).
Proof.
  intros Low Above Top a x Range Read. rewrite store_outside; [exact Read|].
  intros i I Eq. rewrite address_offset in Eq. apply (f_equal U) in Eq.
  rewrite site_value, address_value in Eq by lia. lia.
Qed.

Lemma resident_push b sp original d next :
  0 <= b -> 2642696 + b <= Z.of_nat sp -> Z.of_nat (sp+384) < wordModulus ->
  regs d RSP = address (sp+384) ->
  Resident b original (dmem d) -> dmem next = dmem (saved d) ->
  Resident b original (dmem next).
Proof.
  intros Low Above Top Stack Kept Mem. rewrite Mem.
  unfold saved. cbn [dmem setReg setMem]. rewrite (saved_address sp d Stack).
  refine (resident_trans _ _ _ _ Kept _). apply resident_store; lia.
Qed.

Theorem resident_output b sp original d out :
  0 <= b -> 2642696 + b <= Z.of_nat sp -> Z.of_nat (sp+384) < wordModulus ->
  regs d RSP = address (sp+376) ->
  Resident b original (dmem d) -> Output b d out ->
  Resident b original (dmem (machine out)).
Proof.
  intros Low Above Top Stack Kept Result.
  assert (Slot : callSP d = address (sp+368)).
  { unfold callSP. rewrite Stack.
    replace (address (sp+376)) with (add (address (sp+368)) (W 8)).
    - apply add_sub_restore.
    - unfold address. rewrite W_add_W. apply (f_equal W). lia. }
  rewrite (output_frame _ _ _ Result), Slot.
  refine (resident_trans _ _ _ _ Kept _). apply resident_store; lia.
Qed.

End X64Resident.
Print Assumptions X64Resident.resident_retained X64Resident.resident_output.
