(** Two untouched words of check_a. Absolute stack coordinates remain
    fixed while the nested calls change RSP. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64CheckerCallBytes X64RomNamesHead X64RomPairFrame X64RomPublishResult
  AguaLPhysicalLayout AguaLStatementPost AguaLPhysicalFrame AguaLProtectedMemory.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64CheckerCallBytes
  X64RomNamesHead X64RomPairFrame X64RomPublishResult AguaLPhysicalLayout
  AguaLStatementPost AguaLPhysicalFrame AguaLProtectedMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAOuter.
Local Opaque load X64.store.

Definition addressAt G (i:nat) :=
  W (Z.of_nat (stackLow G) + 1073741760 + Z.of_nat (8*i)).
Definition Slots b G d :=
  forall (i:nat) v, (i=7%nat /\ v=afterCall b) \/ (i=0%nat /\ v=W 0) ->
    load 8 (dmem d) (addressAt G i) = Some (U v).

Definition Watched G q :=
  let a := Z.of_nat (stackLow G) + 1073741760 in
  a <= U q < a+8 \/ a+56 <= U q < a+64.

Lemma cells b G d t :
  LayoutOk G -> StackSize G -> Slots b G d ->
  (forall q, InStack G (Z.to_nat (U q)) -> Watched G q -> dmem t q = dmem d q) ->
  Slots b G t.
Proof.
  intros Layout Size Old Keep i v Which.
  assert (Small : (i <= 7)%nat) by (destruct Which as [[-> _]|[-> _]]; lia).
  rewrite <- (Old i v Which). apply load_ext.
  intros j J. pose proof (layout_stack_end Layout) as EndStack.
  unfold StackSize in Size.
  assert (Location : U (offset (addressAt G i) j) =
    Z.of_nat (stackLow G) + 1073741760 + Z.of_nat (8*i) + Z.of_nat j).
  { unfold offset, addressAt. rewrite !U_W.
    rewrite (Z.mod_small (Z.of_nat (stackLow G) + 1073741760 + Z.of_nat (8*i))) by lia.
    apply Z.mod_small. lia. }
  apply Keep; [unfold InStack; lia|].
  unfold Watched. destruct Which as [[-> _]|[-> _]]; lia.
Qed.

Lemma bytes b G d t :
  LayoutOk G -> StackSize G -> Slots b G d ->
  (forall q, InStack G (Z.to_nat (U q)) ->
     Z.of_nat (stackLow G) + 1073741760 <= U q -> dmem t q = dmem d q) ->
  Slots b G t.
Proof.
  intros Layout Size Old Keep. refine (cells b G d t Layout Size Old _).
  intros q Stack Wd. apply Keep; [exact Stack|]. unfold Watched in Wd. lia.
Qed.

Lemma below_at a i q :
  U a + Z.of_nat i + 8 <= U q -> ~ region (offset a i) 8 q.
Proof.
  intros Above [j [J Eq]]. pose proof (U_range q). pose proof (U_range a).
  assert (U a + Z.of_nat i + 8 < wordModulus) by lia.
  rewrite Eq, offset_add in Above. unfold offset in Above.
  rewrite U_W, Z.mod_small in Above by lia. lia.
Qed.

Lemma below_word a q : U a + 8 <= U q -> ~ region a 8 q.
Proof.
  intros Above. pose proof (below_at a 0 q ltac:(lia)) as Disjoint.
  rewrite offset_zero in Disjoint. exact Disjoint.
Qed.

Lemma between G a i q :
  U a = Z.of_nat (stackLow G) + 1073741760 ->
  (8 <= i <= 48)%nat -> LayoutOk G -> StackSize G ->
  Watched G q -> ~ region (offset a i) 8 q.
Proof.
  intros Space I Layout Size Wd [j [J Eq]]. unfold Watched in Wd.
  pose proof (layout_stack_end Layout). unfold StackSize in Size.
  rewrite Eq, offset_add in Wd. unfold offset in Wd.
  rewrite !U_W, !Z.mod_small in Wd by lia. lia.
Qed.

Lemma post b G n d t :
  LayoutOk G -> StackSize G -> Slots b G d -> TPost G n d t ->
  Distance G t <= 1073741760 -> Slots b G t.
Proof.
  intros Layout Size Old Post Space. refine (bytes b G d t Layout Size Old _).
  intros q Stack Above. apply (pres_outside (tp_memory Post)).
  unfold WritableAddress, Writable. intros [[Low High]|[Array|[Res|Global]]].
  - pose proof (tp_stack Post) as Top. unfold Distance in Space. lia.
  - exact (@layout_stack_array G Layout _ Stack Array).
  - exact (@layout_table_stack G Layout _ (result_in_table Res) Stack).
  - exact (@layout_table_stack G Layout _ (global_in_table Global) Stack).
Qed.

Lemma returned b G m d ls zero ret u :
  LayoutOk G -> StackSize G -> Slots b G d ->
  Published b G m d ls zero ret u ->
  NameSlot (machine u) 7 (afterCall b) /\ NameSlot (machine u) 0 (W 0).
Proof.
  intros Layout Size Old Pub.
  pose proof (pub_space _ _ _ _ _ _ _ _ Pub) as Space.
  pose proof (post b G 5 d (machine u) Layout Size Old
    (pub_post _ _ _ _ _ _ _ _ Pub) ltac:(lia)) as Saved.
  assert (Addr : forall i, offset (regs (machine u) RSP) (8*i) = addressAt G i).
  { intro i. unfold Distance in Space. unfold offset, addressAt. f_equal. lia. }
  unfold NameSlot. rewrite !Addr. split; apply Saved; auto.
Qed.

End X64CheckAOuter.
