(** ROM observations are derived from the one stored ROM, using the exact
    compiler substring search/check. No per-literal memory premise is needed. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompileContext AguaLArrayMemory AguaLHeapView AguaLTable AguaLCompilerWF.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompileContext AguaLArrayMemory AguaLHeapView AguaLTable AguaLCompilerWF.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLRomTable.
Lemma bytePrefix_lookup xs ys : bytePrefix xs ys=true ->
  forall j b,nth_error xs j=Some b -> nth_error ys j=Some b.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] Prefix j b At;
    [destruct j; discriminate|destruct j; discriminate|discriminate|].
  apply andb_true_iff in Prefix; destruct Prefix as [Eq Prefix]; apply Z.eqb_eq in Eq.
  assert (x=y) by (apply unsigned_injective; exact Eq); subst y.
  destruct j; cbn [nth_error] in *; [exact At|eapply IH; eauto].
Qed.
Lemma bytePrefix_length xs ys : bytePrefix xs ys=true -> (List.length xs<=List.length ys)%nat.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] P; try (cbn [List.length]; lia); [discriminate|].
  apply andb_true_iff in P; specialize (IH ys (proj2 P)); cbn [List.length]; lia.
Qed.
Lemma bytes_prefix m xs ys bp : bytePrefix xs ys=true -> BytesAt m ys bp -> BytesAt m xs bp.
Proof. intros Prefix Data j b At; apply Data; eapply bytePrefix_lookup; eauto. Qed.
Lemma rom_descriptor_offset c t d xs : tab c=projectTable t ->
  descriptor d (romOffset (exprContext c) xs)=offset (descriptor d (AguaLTable.romBase t)) (romIdx xs (AguaLTable.rom t)).
Proof.
  intro Table; unfold romOffset; change (descriptor d (tRomBase (tab c)+Z.of_nat (romIdx xs (tRom (tab c))))=offset (descriptor d (AguaLTable.romBase t)) (romIdx xs (AguaLTable.rom t))).
  rewrite Table; unfold projectTable; cbn [tRomBase tRom]; unfold descriptor,slot,addr,offset;
    cbn [base index displacement]; rewrite U_W,W_add_mod; apply f_equal; lia.
Qed.
Theorem table_rom_facts c t d xs : tab c=projectTable t ->
  Z.of_nat (List.length (AguaLTable.rom t))<wordModulus ->
  BytesAt (dmem d) (AguaLTable.rom t) (descriptor d (AguaLTable.romBase t)) ->
  romContains t xs=true -> RomFacts (exprContext c) d xs.
Proof.
  intros Table Fit Data Prefix; split.
  - pose proof (@bytePrefix_length xs _ Prefix) as Size; rewrite length_skipn in Size; lia.
  - rewrite (@rom_descriptor_offset c t d xs Table); eapply bytes_prefix; [exact Prefix|apply bytes_skip,Data].
Qed.
Theorem table_rom_safe c t d xs A : tab c=projectTable t ->
  bytesSafe A (AguaLTable.rom t) (descriptor d (AguaLTable.romBase t)) ->
  romContains t xs=true -> RomSafe (exprContext c) d xs A.
Proof.
  intros Table Safe Prefix j Bound; unfold RomSafe; rewrite (@rom_descriptor_offset c t d xs Table),offset_add.
  apply Safe; pose proof (@bytePrefix_length xs _ Prefix) as Size; rewrite length_skipn in Size; lia.
Qed.
Print Assumptions table_rom_facts.
Print Assumptions table_rom_safe.
End AguaLRomTable.
