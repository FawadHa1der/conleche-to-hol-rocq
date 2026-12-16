(** Non-vacuity witness for the service hypotheses. This model writes
    the next file slice at RSI, sets RAX, and redirects to a real RET in
    the loaded image. No libc, PLT resolution or Linux semantics follow. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64MainArgvReturn
  X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadBytes X64MainReadStep
  X64MainReadLoop AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64MainArgvReturn
  X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadBytes X64MainReadStep
  X64MainReadLoop AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadWitness.

Definition inject (m : memory) dst (ys : list byte) : memory := fun q =>
  if U q <? U dst then m q
  else match nth_error ys (Z.to_nat (U q - U dst)) with
       | Some x => Some x
       | None => m q
       end.

Definition filled d ys :=
  setReg (setMem d (inject (dmem d) (regs d RSI) ys)) RAX (used ys).

Definition sample b (input : list byte) : ReadService := fun n ys src tgt =>
  pc src = site b 2633392 /\
  ((ys = [] /\ skipn n input = []) \/
   (Nonempty ys /\ exists tail, skipn n input = ys ++ tail)) /\
  amount ys <= U (regs (machine src) RDX) /\
  tgt = State (filled (machine src) ys) (site b 1499878).

Definition closeSample b : CloseService := fun src tgt =>
  pc src = site b 2633360 /\ tgt = State (machine src) (site b 1499878).

Local Opaque W U load store.

Lemma injected m dst ys :
  U dst + amount ys <= wordModulus -> BytesAt (inject m dst ys) dst ys.
Proof.
  intros Fit i x At.
  assert (Bound : (i < List.length ys)%nat) by (apply nth_error_Some; rewrite At; discriminate).
  unfold inject, offset. unfold amount in Fit. pose proof (U_range dst).
  rewrite U_W, Z.mod_small by lia.
  rewrite (proj2 (Z.ltb_ge (U dst + Z.of_nat i) (U dst)) ltac:(lia)).
  replace (U dst + Z.of_nat i - U dst) with (Z.of_nat i) by lia.
  rewrite Nat2Z.id, At. reflexivity.
Qed.

Lemma outside m dst ys q :
  U q < U dst \/ U dst + amount ys <= U q ->
  inject m dst ys q = m q.
Proof.
  intro Bound. unfold inject. destruct (U q <? U dst) eqn:Less; [reflexivity|].
  apply Z.ltb_ge in Less.
  assert (Miss : nth_error ys (Z.to_nat (U q - U dst)) = None).
  { apply nth_error_None. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. unfold amount in Bound. lia. }
  rewrite Miss. reflexivity.
Qed.

Lemma fresh_ret f b m :
  FileAt f 1495782 returnAccept -> ImageAt f b m ->
  BytesAt m (site b 1499878) returnAccept.
Proof.
  intros File Image. refine (to_bytes f b m 1499878 1495782 returnAccept Image File _).
  intros i Bound. change (i < 1)%nat in Bound. unfold Offsets. lia.
Qed.

Lemma sample_copy f b sp jobs desc cap ptr xs ys sent :
  0 <= b -> 2642696+b <= U ptr -> Below sp ptr cap ->
  Z.of_nat (sp+48) < wordModulus -> FileAt f 1495782 returnAccept ->
  PrefixRead f b sp jobs desc cap ptr xs sent ->
  regs sent RSI = offset ptr (List.length xs) ->
  U (regs sent RDX) = U cap - amount xs -> amount ys <= U (regs sent RDX) ->
  Copied b sp ptr xs ys sent (filled sent ys) (site b 1499878).
Proof.
  intros Low Base Space Top File [Request _] Dest Count Size.
  destruct Request as (_ & _ & _ & _ & _ & _ & _ & SP & _ & _ & Image).
  unfold Below in Space. pose proof (amount_nonneg xs). pose proof (amount_nonneg ys).
  assert (Where : U (regs sent RSI) = U ptr + amount xs).
  { rewrite Dest. unfold offset, amount in *. rewrite U_W, Z.mod_small by lia. reflexivity. }
  set (m := inject (dmem sent) (regs sent RSI) ys).
  assert (Text : forall a pos, Offsets a pos -> m (site b a) = dmem sent (site b a)).
  { intros a pos Range. apply outside. left. unfold Offsets in Range.
    rewrite site_value by lia. lia. }
  assert (Stack : forall i, (i < 48)%nat -> m (offset (address sp) i) = dmem sent (offset (address sp) i)).
  { intros i Bound. apply outside. right. rewrite address_offset, address_value by lia. lia. }
  assert (After : ImageAt f b m).
  { intros a pos Range. rewrite (Text a pos Range). exact (Image a pos Range). }
  split.
  - split.
    + split.
      * split; [exact (fresh_ret _ _ _ File After)|]. split; [reflexivity|]. split.
        -- intros i I. rewrite SP. apply Stack. lia.
        -- exact Text.
      * split; [reflexivity|]. split; [reflexivity|]. apply load_ext.
        intros j J. rewrite <- (address_offset sp 40), offset_add. apply Stack. lia.
    + split; reflexivity.
  - split; [reflexivity|]. split.
    + intros i I. change (m (offset ptr i) = dmem sent (offset ptr i)).
      apply outside. left. unfold offset. unfold amount in *.
      rewrite U_W, Z.mod_small by lia. lia.
    + change (BytesAt m (regs sent RSI) ys). apply injected. lia.
Qed.

Lemma schedule_sample f b sp jobs desc cap ptr :
  0 <= b -> 2642696+b <= U ptr -> Below sp ptr cap ->
  Z.of_nat (sp+48) < wordModulus -> FileAt f 1495782 returnAccept ->
  forall chunks xs, Forall Nonempty chunks ->
  Schedule (sample b (xs ++ List.concat chunks)) f b sp jobs desc cap ptr xs chunks.
Proof.
  intros Low Base Space Top File chunks. induction chunks as [|ys tail IH]; intros xs Good.
  - cbn [List.concat Schedule]. intros sent Req Dest Count Size.
    exists (filled sent []),(site b 1499878). split.
    + split; [reflexivity|]. split.
      * left. split; [reflexivity|]. rewrite app_nil_r. apply skipn_all.
      * split; [exact (Z.lt_le_incl _ _ Size)|reflexivity].
    + exact (sample_copy f b sp jobs desc cap ptr xs [] sent
          Low Base Space Top File Req Dest Count (Z.lt_le_incl _ _ Size)).
  - apply Forall_cons_iff in Good as [Nonzero Valid]. cbn [List.concat Schedule]. split.
    + intros sent Req Dest Count Size.
      exists (filled sent ys),(site b 1499878). split.
      * split; [reflexivity|]. split.
        -- right. split; [exact Nonzero|]. exists (List.concat tail).
           rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
        -- split; [exact (Z.lt_le_incl _ _ Size)|reflexivity].
      * exact (sample_copy f b sp jobs desc cap ptr xs ys sent
          Low Base Space Top File Req Dest Count (Z.lt_le_incl _ _ Size)).
    + rewrite app_assoc. exact (IH (xs ++ ys) Valid).
Qed.

Theorem sample_services f b sp jobs desc cap ptr chunks :
  0 <= b -> 2642696+b <= U ptr -> Below sp ptr cap ->
  Z.of_nat (sp+48) < wordModulus -> FileAt f 1495782 returnAccept ->
  Forall Nonempty chunks ->
  Schedule (sample b (List.concat chunks)) f b sp jobs desc cap ptr [] chunks /\
  Finishes (closeSample b) f b sp jobs desc ptr (List.concat chunks).
Proof.
  intros Low Base Space Top File Good. split.
  - exact (schedule_sample f b sp jobs desc cap ptr Low Base Space Top File chunks [] Good).
  - intros out (_ & _ & _ & _ & _ & _ & Image) _.
    exists out,(site b 1499878). split; [split; reflexivity|]. split.
    + split.
      * split; [exact (fresh_ret _ _ _ File Image)|]. split; [reflexivity|].
        split; intros; reflexivity.
      * repeat split; reflexivity.
    + intros i I. reflexivity.
Qed.

End X64MainReadWitness.
Print Assumptions X64MainReadWitness.sample_services.
