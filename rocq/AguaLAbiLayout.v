(** Exact region partition and finite table restrictions of the pinned ABI
    setup. These describe memory geometry, without assuming execution or a
    checker verdict. The two external byte buffers are outside the region. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFunctionTrees AguaLTable AguaLPhysicalLayout.
Import ListNotations X64Words AguaLFunctionTrees AguaLTable AguaLPhysicalLayout.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiLayout.
Definition abiSlot : nat := 2^35.
Definition abiStack : nat := 2^30.
Definition abiWords : nat := 2^32.
Definition abiFuel : nat := 2^62-1.
Definition abiInl : nat := 1.
Definition abiFuelM : nat := abiFuel-abiInl.
Definition nbuf t := Nat.min (nb t) 2.
Definition slotOf t p := p+2-nbuf t.
Definition nslot t := slotOf t (nb t+nw t)-(match tbl t with Some _=>1|None=>0 end).
Definition abiSz t a := match tbl64 t a with Some _=>min64 t a|None=>abiWords end.
Definition abiOff t p := match tbl64 t (wAt t p) with Some c=>c|None=>abiSlot*slotOf t p end.
Definition abiNeed t := abiSlot*nslot t.
Definition drvSave := abiNeed.
Definition drvNeed t := abiNeed t+16.
Definition tableSaveEnd t := 16+24*(nb t+nw t)+8*romWords t+8*nxres t+8*ng t+32.
Definition abiTblOk t := match tbl t with
| None=>true
| Some (a,c)=>(Nat.leb (tableSaveEnd t) c && Nat.leb (c+8*min64 t (AguaL.tier0 a)) (2^31)) &&
    ((match treeFind (arrayCode (AguaL.tier0 a)) (lmap t) with Some p=>Nat.eqb p (nb t+nw t-1)|None=>false end)
      && Nat.ltb (nb t) (nb t+nw t)) end.
Definition abiTabOk t :=
  ((Nat.eqb (nb t) 2 && Nat.leb (tableSaveEnd t) (2^31)) && Nat.ltb (abiNeed t) (2^64)) &&
  forallb (fun x=>Nat.ltb (snd x) (2^31)) (mins t) && abiTblOk t.
Definition abiLayout t base input inputLength pins pinLength :=
  PhysicalLayout t base
    (fun p=>if Nat.eqb p 0 then input else if Nat.eqb p 1 then pins else base+abiOff t p)
    (fun p=>if Nat.eqb p 0 then inputLength else if Nat.eqb p 1 then pinLength else abiSz t (wAt t p))
    (base+abiSlot) (base+abiSlot+abiStack) 0.
Unset Implicit Arguments.
Record AbiGeom (t:descriptorTable) (base regionLength input inputLength pins pinLength:nat) : Prop := {
  abi_geom_need : abiNeed t<=regionLength;
  abi_geom_region : (Z.of_nat (base+regionLength)<wordModulus)%Z;
  abi_geom_input : (Z.of_nat (input+inputLength)<wordModulus)%Z;
  abi_geom_pins : (Z.of_nat (pins+pinLength)<wordModulus)%Z;
  abi_geom_input_region : forall x,input<=x<input+inputLength -> x<base \/ base+regionLength<=x;
  abi_geom_pins_region : forall x,pins<=x<pins+pinLength -> x<base \/ base+regionLength<=x;
  abi_geom_buffers : forall x,input<=x<input+inputLength -> ~(pins<=x<pins+pinLength)
}.
Set Implicit Arguments.
Theorem abi_slot_value : Z.of_nat abiSlot=34359738368%Z.
Proof. unfold abiSlot; rewrite Nat2Z.inj_pow; reflexivity. Qed.
Theorem abi_stack_value : Z.of_nat abiStack=1073741824%Z.
Proof. unfold abiStack; rewrite Nat2Z.inj_pow; reflexivity. Qed.
Theorem abi_words_value : Z.of_nat abiWords=4294967296%Z.
Proof. unfold abiWords; rewrite Nat2Z.inj_pow; reflexivity. Qed.
Theorem abi_fuel_allowance : abiFuelM+abiInl=abiFuel.
Proof.
  assert (Bound:2<=2^62) by (change (2^1<=2^62); apply Nat.pow_le_mono_r; lia).
  unfold abiFuelM,abiFuel,abiInl; lia.
Qed.
Theorem abi_layout_table t base input inputLength pins pinLength :
  layoutTable (abiLayout t base input inputLength pins pinLength)=t.
Proof. reflexivity. Qed.
Theorem abi_layout_word_address t base input inputLength pins pinLength p : 2<=p ->
  arrayAddress (abiLayout t base input inputLength pins pinLength) p=base+abiOff t p.
Proof. intro P; unfold abiLayout; cbn [arrayAddress].
  rewrite (proj2 (Nat.eqb_neq p 0) ltac:(lia)),(proj2 (Nat.eqb_neq p 1) ltac:(lia)); reflexivity. Qed.
Theorem abi_layout_word_size t base input inputLength pins pinLength p : 2<=p ->
  arraySize (abiLayout t base input inputLength pins pinLength) p=abiSz t (wAt t p).
Proof. intro P; unfold abiLayout; cbn [arraySize].
  rewrite (proj2 (Nat.eqb_neq p 0) ltac:(lia)),(proj2 (Nat.eqb_neq p 1) ltac:(lia)); reflexivity. Qed.
Print Assumptions abi_fuel_allowance.
End AguaLAbiLayout.
