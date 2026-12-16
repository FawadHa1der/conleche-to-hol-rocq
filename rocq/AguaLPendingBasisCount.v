(** Resolve the actual staged ROM indirection for each raw and
    pre-annotated basis. The ROM is a prefix; callers may supply trailing bytes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLRomNameModel AguaLRomInputPrefix
  AguaCheckerPinStage AguaCheckerSourceProgram AguaCheckerSourcePart042
  AguaCheckerSourcePart043 AguaCheckerSourcePart044 AguaCheckerSourcePart045
  AguaLPendingInstallFrame AguaLPendingSourceWidth.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLRomNameModel AguaLRomInputPrefix AguaLPendingSourceWidth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBasisCount.

Definition ROM m := exists tail, bytes m 244 = (checkerPinROM ++ tail)%list.
Definition code kind := W (match kind with
  | BasisEq => 0 | BasisNat => 1 | BasisEmpty => 2 | BasisFalse => 3 | BasisQuot => 4 end).
Definition offset kind := W (match kind with
  | BasisEq => 4325 | BasisNat => 5199 | BasisEmpty => 6206
  | BasisFalse => 6513 | BasisQuot => 6819 end).
Definition slotAddress slot := add (W 1600) (mul (W 8) slot).

Definition rawOffset kind := W (match kind with
  | BasisEq => 248 | BasisNat => 1122 | BasisEmpty => 2129
  | BasisFalse => 2436 | BasisQuot => 2742 end).
Definition slotIndex (annotated : bool) kind :=
  if annotated then add (code kind) (W 5) else code kind.
Definition slotOffset (annotated : bool) kind :=
  if annotated then offset kind else rawOffset kind.

Lemma directory annotated kind :
  romWord checkerPinROM (slotAddress (slotIndex annotated kind)) = Some (slotOffset annotated kind).
Proof. destruct annotated, kind; vm_compute; reflexivity. Qed.

Lemma counts annotated kind :
  romWord checkerPinROM (add (W 1600) (slotOffset annotated kind)) =
  Some (W (Z.of_nat (basis_width kind))).
Proof. destruct annotated, kind; vm_compute; reflexivity. Qed.

Lemma in_range kind : (U (W 5) <=? U (code kind)) = false.
Proof. destruct kind; reflexivity. Qed.

Lemma word_code : lookup AguaCheckerSourceProgram "rom_u64" = Some AguaCheckerSourceFn1464.
Proof. reflexivity. Qed.
Lemma slot_code : lookup AguaCheckerSourceProgram "rci_slot" = Some AguaCheckerSourceFn1386.
Proof. reflexivity. Qed.
Lemma block_code : lookup AguaCheckerSourceProgram "rci_block" = Some AguaCheckerSourceFn1375.
Proof. reflexivity. Qed.
Lemma rom_code : lookup AguaCheckerSourceProgram "rom_basis_decls_a" = Some AguaCheckerSourceFn1440.
Proof. reflexivity. Qed.

Lemma raw_code : lookup AguaCheckerSourceProgram "rom_basis_decls" = Some AguaCheckerSourceFn1439.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run checkerPinROM W U add mul ld8x8 len8 code offset.

Lemma retained k name args m values after :
  ROM m -> run AguaCheckerSourceProgram k name args m = Ok (values,after) ->
  ROM after.
Proof.
  intros [tail Before] Run. exists tail.
  exact (eq_trans (AguaLPendingInstallFrame.preserved _ _ _ _ _ _
    (from_run _ _ _ _ _ _ Run)) Before).
Qed.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl] in H.

Lemma read_word fuel addr value m vs t :
  ROM m -> romWord checkerPinROM addr = Some value ->
  run AguaCheckerSourceProgram fuel "rom_u64" [addr] m = Ok (vs,t) ->
  hd (W 0) vs = value.
Proof.
  intros [tail Prefix] Expected Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ word_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1464 body] in Body. reduce_body Body.
  destruct (U (len8 m 244) <? U (add addr (W 8))); reduce_body Body; [discriminate|].
  destruct (U (add addr (W 8)) <? U addr); reduce_body Body; [discriminate|].
  destruct (ld8x8 m (ArrBytes 244) addr) as [w|err] eqn:Read;
    reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig.
  pose proof (rom_word_checked _ _ _ Read) as Actual.
  rewrite Prefix, (rom_word_append _ tail _ _ Expected) in Actual.
  injection Actual as Same. subst w. rewrite Result. reflexivity.
Qed.

Lemma slot fuel annotated kind m vs t :
  ROM m ->
  run AguaCheckerSourceProgram fuel "rci_slot" [slotIndex annotated kind] m = Ok (vs,t) ->
  hd (W 0) vs = add (W 1600) (slotOffset annotated kind).
Proof.
  intros Pins Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ slot_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1386 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64"
    [add (W 1600) (mul (W 8) (slotIndex annotated kind))] m)
    as [[offsets after]|err] eqn:Read; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig.
  pose proof (read_word _ _ _ _ _ _ Pins (directory annotated kind) Read) as Value.
  rewrite Result. cbn [retVal hd]. rewrite Value. reflexivity.
Qed.

Lemma block fuel annotated kind m vs t :
  ROM m ->
  run AguaCheckerSourceProgram fuel "rci_block" [slotIndex annotated kind] m = Ok (vs,t) ->
  hd (W 0) (tl vs) = W (Z.of_nat (basis_width kind)).
Proof.
  intros Pins Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1375 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_slot" [slotIndex annotated kind] m)
    as [[slots m1]|err] eqn:Slot; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [hd (W 0) slots] m1)
    as [[sizes m2]|err] eqn:Size; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_fresh" [] m2)
    as [[reset m3]|err]; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [hd (W 0) sizes] m3)
    as [[bases m4]|err]; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_block_to"
    [add (hd (W 0) slots) (W 8);hd (W 0) bases;hd (W 0) sizes] m4)
    as [[out final]|err]; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig. rewrite Result.
  rewrite (slot k annotated kind m slots m1 Pins Slot) in Size.
  exact (read_word k _ _ m1 sizes m2 (retained _ _ _ _ _ _ Pins Slot) (counts annotated kind) Size).
Qed.

Theorem count fuel kind m vs t :
  ROM m ->
  run AguaCheckerSourceProgram fuel "rom_basis_decls_a" [code kind] m = Ok (vs,t) ->
  hd (W 0) (tl vs) = W (Z.of_nat (basis_width kind)).
Proof.
  intros Pins Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rom_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1440 body] in Body. reduce_body Body.
  rewrite (in_range kind) in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_block" [add (code kind) (W 5)] m)
    as [[values after]|err] eqn:Read; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig. rewrite Result.
  exact (block k true kind m values after Pins Read).
Qed.

Theorem raw_count fuel kind m vs t :
  ROM m ->
  run AguaCheckerSourceProgram fuel "rom_basis_decls" [code kind] m = Ok (vs,t) ->
  hd (W 0) (tl vs) = W (Z.of_nat (basis_width kind)).
Proof.
  intros Pins Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ raw_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1439 body] in Body. reduce_body Body.
  rewrite (in_range kind) in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_block" [code kind] m)
    as [[values after]|err] eqn:Read; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig. rewrite Result.
  exact (block k false kind m values after Pins Read).
Qed.

End AguaLPendingBasisCount.
Print Assumptions AguaLPendingBasisCount.directory AguaLPendingBasisCount.counts
  AguaLPendingBasisCount.count AguaLPendingBasisCount.raw_count.
