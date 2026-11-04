(** Pinned upstream MemRel, using concrete byte memory and the checked table
    map. This records representation and ownership, not program execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout.
Import X64Words X64 X64Memory X64MemoryOwnership AguaLTable AguaLTableFacts AguaLPhysicalLayout.
Set Implicit Arguments.
Module AguaLPhysicalMemory.
Definition tableCell G off := W (Z.of_nat (tableAddress G)+off).
Definition romStart G := (tableAddress G+16+24*(nb (layoutTable G)+nw (layoutTable G)))%nat.
Record MemRel G m d : Prop := {
  mem_size8 : forall a,dom8 (layoutTable G) a=true -> List.length (AguaL.bytes m a)=arraySize G (pos8 (layoutTable G) a);
  mem_size64 : forall a,dom64 (layoutTable G) a=true -> List.length (AguaL.words m a)=arraySize G (pos64 (layoutTable G) a);
  mem_get8 : forall a,dom8 (layoutTable G) a=true -> forall i value,
    nth_error (AguaL.bytes m a) i=Some value -> d (address (arrayAddress G (pos8 (layoutTable G) a)+i))=Some value;
  mem_get64 : forall a,dom64 (layoutTable G) a=true -> forall i value,
    nth_error (AguaL.words m a) i=Some value -> load 8 d (address (arrayAddress G (pos64 (layoutTable G) a)+8*i))=Some (U value);
  mem_limit : load 8 d (tableCell G 8)=Some (U (address (stackLow G)));
  mem_base : forall p,(p<nb (layoutTable G)+nw (layoutTable G))%nat ->
    load 8 d (tableCell G (dbase (layoutTable G) p))=Some (U (address (arrayAddress G p)));
  mem_length : forall p,(p<nb (layoutTable G)+nw (layoutTable G))%nat ->
    load 8 d (tableCell G (dlen (layoutTable G) p))=Some (U (address (arraySize G p)));
  mem_halves : forall p,(nb (layoutTable G)<=p)%nat -> (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
    load 8 d (tableCell G (dlen32 (layoutTable G) p))=Some (U (address (2*arraySize G p)));
  mem_rom : forall i value,nth_error (rom (layoutTable G)) i=Some value -> d (address (romStart G+i))=Some value;
  mem_stack : forall x,InStack G x -> Owned d (address x);
  mem_result : forall x,InResult G x -> Owned d (address x);
  mem_global : forall g,(g<ng (layoutTable G))%nat -> load 8 d (address (globalAddress G g))=Some (U (AguaL.globals m g))
}.
Lemma address_offset x i : offset (address x) i=address (x+i).
Proof. unfold offset,address; rewrite U_W,W_add_mod,Nat2Z.inj_add; reflexivity. Qed.
Lemma rom_padded t : (List.length (rom t)<=8*romWords t)%nat.
Proof.
  unfold romWords; rewrite <-romLen_eq.
  pose proof (Nat.div_mod (romLen t+7) 8 ltac:(lia)); pose proof (Nat.mod_upper_bound (romLen t+7) 8 ltac:(lia)); lia.
Qed.
Lemma rom_layout_end G : LayoutOk G -> (Z.of_nat (romStart G)+Z.of_nat (List.length (rom (layoutTable G)))<wordModulus)%Z.
Proof.
  intro L; pose proof (layout_table_end L) as E; pose proof (rom_padded (layoutTable G)) as Pad.
  unfold tableEnd,globalStart,resultStart,descriptorEnd,romStart in *.
  repeat rewrite Nat2Z.inj_add in E; repeat rewrite Nat2Z.inj_mul in E.
  repeat rewrite Nat2Z.inj_add; repeat rewrite Nat2Z.inj_mul; lia.
Qed.
Lemma mem_minimum G m d a k : LayoutOk G -> MemRel G m d -> dom64 (layoutTable G) a=true ->
  (k<min64 (layoutTable G) a)%nat -> (k<List.length (AguaL.words m a))%nat.
Proof. intros L M Dom B; rewrite (mem_size64 M a Dom); pose proof (layout_minimum L a Dom); lia. Qed.
Print Assumptions rom_layout_end.
Print Assumptions mem_minimum.
End AguaLPhysicalMemory.
