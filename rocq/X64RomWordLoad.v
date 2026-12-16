(** A concrete ld8x8 at cursor 2, in the heap after intern_nanon.
    The 64-bit little-endian load starts two bytes into the array.
    It uses byte ownership, without an alignment premise. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CheckAPinStart X64PinReads X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomParentFrame X64RomParentSteps X64RomWordBytes X64NanonResumeNumeric
  AguaL AguaLCompilerLeaf AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiInitialHeap AguaLCheckLoadedNanonPush AguaLCheckLoadedPins
  AguaCheckerInlinedData AguaCheckerTable.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CheckAPinStart X64PinReads X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomParentFrame X64RomParentSteps X64RomWordBytes X64NanonResumeNumeric
  AguaLCompilerLeaf AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiInitialHeap AguaLCheckLoadedNanonPush.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomWordLoad.

Lemma pin_word_prefix : exists rest, AguaCheckerInlinedData0001 =
  [B 1; B 0; B 2; B 0; B 0; B 0; B 0; B 0; B 0; B 0] ++ rest.
Proof. exists (skipn 10 AguaCheckerInlinedData0001). reflexivity. Qed.

Local Opaque load checkerTable nanonPushed AguaCheckerInlinedData0001.

Lemma source_word input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  AguaL.ld8x8 (nanonPushed input pins) (AguaL.ArrBytes pinsArray) (W 2) = AguaL.Ok (W 2).
Proof.
  intro Match. unfold AguaL.ld8x8. cbn [AguaL.src8]. rewrite pushed_bytes, Match.
  assert (Fits : U (W 2) + 8 <= Z.of_nat (List.length (AguaCheckerInlinedData0001 ++ extra))).
  { rewrite List.length_app, Nat2Z.inj_add, AguaLCheckLoadedPins.pin_rom_size.
    change (U (W 2)) with 2. lia. }
  rewrite (proj2 (Z.leb_le _ _) Fits).
  destruct pin_word_prefix as [rest Prefix]. rewrite Prefix. reflexivity.
Qed.

Lemma pin_word_bytes pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  forall j, (j < 8)%nat -> nth_error pins (2+j) = Some (byteAt j 2).
Proof.
  intros Match j Range. destruct pin_word_prefix as [rest Prefix].
  rewrite Match, Prefix. do 8 (destruct j as [|j]; [reflexivity|]). lia.
Qed.

Lemma physical_word G input pins extra d :
  layoutTable G = checkerTable -> MemRel G (nanonPushed input pins) (dmem d) ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  load 8 (dmem d) (offset (pinBase G) 2) = Some (U (W 2)).
Proof.
  intros Table Memory Match. destruct pins_location as [Dom _]. rewrite <- Table in Dom.
  apply (@load_cells 8 (dmem d) (offset (pinBase G) 2) 2).
  intros j Range. rewrite offset_add. unfold pinBase. rewrite address_offset.
  apply (mem_get8 Memory pinsArray Dom (2+j)%nat). rewrite pushed_bytes.
  exact (pin_word_bytes pins extra Match j Range).
Qed.

Definition widthCheck limit := subFlags limit (W 8) (sub limit (W 8)).
Definition lastStart limit := sub limit (W 8).
Definition cursorCheck limit :=
  subFlags (W 2) (lastStart limit) (sub (W 2) (lastStart limit)).

Lemma word_checks limit :
  10 <= U limit -> test CB (widthCheck limit) = false /\
  test CA (cursorCheck limit) = false.
Proof.
  intro Bound. split.
  - unfold widthCheck. rewrite cmp_unsigned_below. apply Z.ltb_ge.
    change (U (W 8)) with 8. lia.
  - assert (Enough : 2 <= U (lastStart limit)).
    { unfold lastStart. rewrite sub_unsigned. change (U (W 8)) with 8.
      rewrite Z.mod_small; [lia|]. pose proof (U_range limit). lia. }
    unfold cursorCheck. cbn [test]. rewrite sub_carry_unsigned, sub_zero_equal.
    change (U (W 2)) with 2.
    destruct (2 <? U (lastStart limit)) eqn:Cmp; [reflexivity|].
    apply Z.ltb_ge in Cmp.
    rewrite (proj2 (Z.eqb_eq 2 (U (lastStart limit))) ltac:(lia)). reflexivity.
Qed.

Definition wordOperands d limit := setReg (setReg d RAX (W 2)) RDX limit.
Definition widthTested d limit := setFlags (wordOperands d limit) (widthCheck limit).
Definition remaining d limit :=
  setReg (setFlags (widthTested d limit) (widthCheck limit)) RDX (lastStart limit).
Definition cursorTested d limit := setFlags (remaining d limit) (cursorCheck limit).
Definition atWord d limit base := setReg (cursorTested d limit) RCX base.
Definition loadedWord d limit base := setReg (atWord d limit base) RAX (W 2).

Lemma word_address d limit base :
  addr (atWord d limit base) (Addr RCX (Some (RAX,Sc1)) 0) = offset base 2.
Proof.
  change (W (U base + 0 + 1 * 2) = W (U base + 2)).
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma load_steps b d limit base n Q :
  WordImage b (dmem d) -> NameSlot d 6 (W 2) ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U limit) ->
  10 <= U limit ->
  load 8 (dmem d) (addr d (slot R15 24)) = Some (U base) ->
  load 8 (dmem d) (offset base 2) = Some (U (W 2)) ->
  resume n Q (State (loadedWord d limit base) (romNameOffset b 252)) ->
  resume (9+n) Q (State d (romNameOffset b 209)).
Proof.
  intros Image Index Length Bound Base Read Next.
  destruct (word_checks limit Bound) as [Width Cursor].
  eapply (word_step b _ _ d _ _ _ _ (op_209 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 2)).
  split; [rewrite parent_sp48; exact Index|]. rewrite W_U, writeReg64. cbn [All].
  eapply (word_step b _ _ (setReg d RAX (W 2)) _ _ _ _ (op_214 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U limit).
  split; [exact Length|]. rewrite W_U, writeReg64. cbn [All].
  eapply (word_step b _ _ (wordOperands d limit) _ _ _ _ (op_221 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [All].
  eapply (word_step b _ _ (widthTested d limit) _ _ _ _ (op_225 b)); [exact Image|].
  cbn [interp]. change (test CB (status (widthTested d limit))) with (test CB (widthCheck limit)).
  rewrite Width. cbn [All].
  eapply (word_step b _ _ (widthTested d limit) _ _ _ _ (op_231 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (word_step b _ _ (remaining d limit) _ _ _ _ (op_235 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  eapply (word_step b _ _ (cursorTested d limit) _ _ _ _ (op_238 b)); [exact Image|].
  cbn [interp]. change (test CA (status (cursorTested d limit))) with (test CA (cursorCheck limit)).
  rewrite Cursor. cbn [All].
  eapply (word_step b _ _ (cursorTested d limit) _ _ _ _ (op_244 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U base).
  split; [exact Base|]. rewrite W_U, writeReg64. cbn [All].
  eapply (word_step b _ _ (atWord d limit base) _ _ _ _ (op_248 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 2)).
  split; [rewrite word_address; exact Read|]. rewrite W_U, writeReg64. exact Next.
Qed.

Lemma loaded_frame b G input pins origin d limit base :
  ParentFrame b G input pins origin d ->
  ParentFrame b G input pins origin (loadedWord d limit base).
Proof.
  intros [Mem Bounds SP Table Fuel Vec Keep Image Start Tag Ret].
  constructor; [exact Mem|exact Bounds|exact SP|exact Table|exact Fuel|exact Vec|
                exact Keep|exact Image|exact Start|exact Tag|exact Ret].
Qed.

End X64RomWordLoad.
