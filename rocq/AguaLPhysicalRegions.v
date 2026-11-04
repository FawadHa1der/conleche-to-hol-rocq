(** Concrete table/array byte addresses lie in the corresponding physical
    regions. These bounds turn layout separation into machine frame facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Memory X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPhysicalRegions.
Definition baseAddress G p := tableAddress G+16+8*p.
Definition lengthAddress G p := tableAddress G+16+8*(nb (layoutTable G)+nw (layoutTable G))+8*p.
Definition halvesAddress G p := tableAddress G+16+16*(nb (layoutTable G)+nw (layoutTable G))+8*p.
Lemma base_cell G p : tableCell G (dbase (layoutTable G) p)=address (baseAddress G p).
Proof. unfold tableCell,dbase,address,baseAddress; repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; f_equal; ring. Qed.
Lemma length_cell G p : tableCell G (dlen (layoutTable G) p)=address (lengthAddress G p).
Proof. unfold tableCell,dlen,address,lengthAddress; repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; f_equal; ring. Qed.
Lemma halves_cell G p : tableCell G (dlen32 (layoutTable G) p)=address (halvesAddress G p).
Proof. unfold tableCell,dlen32,address,halvesAddress; repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; f_equal; ring. Qed.
Lemma table_address_bound G x : LayoutOk G -> InTable G x -> (Z.of_nat x<wordModulus)%Z.
Proof. intros L [_ X]; pose proof (layout_table_end L); lia. Qed.
Lemma coordinate_offset x i : (Z.of_nat (x+i)<wordModulus)%Z -> Z.to_nat (U (offset (address x) i))=x+i.
Proof. intro B; rewrite address_offset,address_value by exact B; apply Nat2Z.id. Qed.
Lemma base_cell_table G p i : p<nb (layoutTable G)+nw (layoutTable G) -> i<8 -> InTable G (baseAddress G p+i).
Proof. unfold InTable,baseAddress,tableEnd,globalStart,resultStart,descriptorEnd; lia. Qed.
Lemma length_cell_table G p i : p<nb (layoutTable G)+nw (layoutTable G) -> i<8 -> InTable G (lengthAddress G p+i).
Proof. unfold InTable,lengthAddress,tableEnd,globalStart,resultStart,descriptorEnd; lia. Qed.
Lemma halves_cell_table G p i : p<nb (layoutTable G)+nw (layoutTable G) -> i<8 -> InTable G (halvesAddress G p+i).
Proof. unfold InTable,halvesAddress,tableEnd,globalStart,resultStart,descriptorEnd; lia. Qed.
Lemma rom_byte_table G i : i<List.length (rom (layoutTable G)) -> InTable G (romStart G+i).
Proof. intro I; pose proof (rom_padded (layoutTable G)); unfold InTable,romStart,tableEnd,globalStart,resultStart,descriptorEnd; lia. Qed.
Lemma byte_cell_array G p i : p<nb (layoutTable G) -> i<arraySize G p -> InArrays G (arrayAddress G p+i).
Proof. intros P I; apply byte_array_in_arrays with (p:=p); [exact P|unfold InByteArray; lia]. Qed.
Lemma word_cell_array G p i j : nb (layoutTable G)<=p -> p<nb (layoutTable G)+nw (layoutTable G) ->
  i<arraySize G p -> j<8 -> InArrays G (arrayAddress G p+8*i+j).
Proof. intros P B I J; apply word_array_in_arrays with (p:=p); [exact P|exact B|unfold InWordArray; lia]. Qed.
Lemma byte_cell_bound G p i : LayoutOk G -> p<nb (layoutTable G) -> i<arraySize G p ->
  (Z.of_nat (arrayAddress G p+i)<wordModulus)%Z.
Proof. intros L P I; pose proof (@layout_byte_end G p L P); rewrite Nat2Z.inj_add; lia. Qed.
Lemma word_cell_bound G p i j : LayoutOk G -> nb (layoutTable G)<=p -> p<nb (layoutTable G)+nw (layoutTable G) ->
  i<arraySize G p -> j<8 -> (Z.of_nat (arrayAddress G p+8*i+j)<wordModulus)%Z.
Proof. intros L P B I J; pose proof (@layout_word_end G p L P B); repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; lia. Qed.
Lemma table_not_stack G x : LayoutOk G -> InTable G x -> ~InStack G x.
Proof. intros L; exact (@layout_table_stack G L x). Qed.
Lemma array_not_stack G x : LayoutOk G -> InArrays G x -> ~InStack G x.
Proof. intros L Arr St; exact (@layout_stack_array G L x St Arr). Qed.
Print Assumptions word_cell_bound.
Print Assumptions array_not_stack.
End AguaLPhysicalRegions.
