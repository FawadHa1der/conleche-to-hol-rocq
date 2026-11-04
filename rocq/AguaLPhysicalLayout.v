(** Physical layout from pinned Compiler/Rel.lean. Addresses remain natural
    coordinates until conversion to actual 64-bit addresses; LayoutOk records
    the upstream nonwrapping and separation conditions, not a simulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCompileContext AguaLTable AguaLTableFacts.
Import X64Words AguaLCompileContext AguaLTable AguaLTableFacts.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPhysicalLayout.
Record physicalLayout := PhysicalLayout {
  layoutTable : descriptorTable;
  tableAddress : nat;
  arrayAddress : nat -> nat;
  arraySize : nat -> nat;
  stackLow : nat;
  stackHigh : nat;
  entryArguments : nat
}.
Definition descriptorEnd G := tableAddress G+16+24*(nb (layoutTable G)+nw (layoutTable G))+8*romWords (layoutTable G).
Definition resultStart G := descriptorEnd G.
Definition globalStart G := resultStart G+8*nxres (layoutTable G).
Definition tableEnd G := globalStart G+8*ng (layoutTable G)+8*entryArguments G.
Definition globalAddress G g := globalStart G+8*g.
Definition resultAddress G i := resultStart G+8*(i-maxRes).
Definition InTable G x := tableAddress G<=x /\ x<tableEnd G.
Definition InDescriptor G x := tableAddress G<=x /\ x<descriptorEnd G.
Definition InResult G x := resultStart G<=x /\ x<globalStart G.
Definition InGlobal G x := globalStart G<=x /\ x<globalStart G+8*ng (layoutTable G).
Definition InStack G x := stackLow G<=x /\ x<stackHigh G.
Definition InArray G p x := arrayAddress G p<=x /\ x<arrayAddress G p+width (layoutTable G) p*arraySize G p.
Definition InByteArray G p x := arrayAddress G p<=x /\ x<arrayAddress G p+arraySize G p.
Definition InWordArray G p x := arrayAddress G p<=x /\ x<arrayAddress G p+8*arraySize G p.
Definition InArrays G x := exists p,p<nb (layoutTable G)+nw (layoutTable G) /\ InArray G p x.
Definition address x := W (Z.of_nat x).
Record LayoutOk G : Prop := {
  layout_table_end : (Z.of_nat (tableEnd G)<wordModulus)%Z;
  layout_stack_end : (Z.of_nat (stackHigh G)<wordModulus)%Z;
  layout_stack_order : stackLow G<=stackHigh G;
  layout_array_end : forall p,p<nb (layoutTable G)+nw (layoutTable G) ->
    (Z.of_nat (arrayAddress G p+width (layoutTable G) p*arraySize G p)<wordModulus)%Z;
  layout_table_stack : forall x,InTable G x -> ~InStack G x;
  layout_table_array : forall x,InTable G x -> ~InArrays G x;
  layout_stack_array : forall x,InStack G x -> ~InArrays G x;
  layout_array_disjoint : forall p,p<nb (layoutTable G)+nw (layoutTable G) ->
    forall q,q<nb (layoutTable G)+nw (layoutTable G) -> p<>q -> forall x,InArray G p x -> ~InArray G q x;
  layout_minimum : forall a,dom64 (layoutTable G) a=true -> min64 (layoutTable G) a<=arraySize G (pos64 (layoutTable G) a);
  layout_relative : forall a off,dom64 (layoutTable G) a=true -> tbl64 (layoutTable G) a=Some off ->
    arrayAddress G (pos64 (layoutTable G) a)=tableAddress G+off
}.
Lemma byte_width t p : p<nb t -> width t p=1.
Proof. intro H; unfold width; apply Nat.ltb_lt in H; now rewrite H. Qed.
Lemma word_width t p : nb t<=p -> width t p=8.
Proof. intro H; unfold width; apply Nat.ltb_ge in H; now rewrite H. Qed.
Lemma byte_array_iff G p x : p<nb (layoutTable G) -> (InByteArray G p x <-> InArray G p x).
Proof. intro P; unfold InByteArray,InArray; rewrite byte_width by exact P; lia. Qed.
Lemma word_array_iff G p x : nb (layoutTable G)<=p -> (InWordArray G p x <-> InArray G p x).
Proof. intro P; unfold InWordArray,InArray; rewrite word_width by exact P; tauto. Qed.
Lemma byte_array_in_arrays G p x : p<nb (layoutTable G) -> InByteArray G p x -> InArrays G x.
Proof. intros P I; exists p; split; [lia|now apply byte_array_iff]. Qed.
Lemma word_array_in_arrays G p x : nb (layoutTable G)<=p -> p<nb (layoutTable G)+nw (layoutTable G) ->
  InWordArray G p x -> InArrays G x.
Proof. intros P B I; exists p; split; [exact B|now apply word_array_iff]. Qed.
Lemma layout_byte_end G p : LayoutOk G -> p<nb (layoutTable G) ->
  (Z.of_nat (arrayAddress G p)+Z.of_nat (arraySize G p)<wordModulus)%Z.
Proof. intros L P; pose proof (layout_array_end L (p:=p) ltac:(lia)) as E; rewrite byte_width in E by exact P; rewrite Nat.mul_1_l,Nat2Z.inj_add in E; exact E. Qed.
Lemma layout_word_end G p : LayoutOk G -> nb (layoutTable G)<=p -> p<nb (layoutTable G)+nw (layoutTable G) ->
  (Z.of_nat (arrayAddress G p)+8*Z.of_nat (arraySize G p)<wordModulus)%Z.
Proof. intros L P B; pose proof (layout_array_end L B) as E; rewrite word_width in E by exact P; rewrite Nat2Z.inj_add,Nat2Z.inj_mul in E; exact E. Qed.
Lemma result_in_table G x : InResult G x -> InTable G x.
Proof. unfold InResult,InTable,tableEnd,globalStart,resultStart,descriptorEnd; lia. Qed.
Lemma global_in_table G x : InGlobal G x -> InTable G x.
Proof. unfold InGlobal,InTable,tableEnd,globalStart,resultStart,descriptorEnd; lia. Qed.
Lemma global_not_result G x : InGlobal G x -> ~InResult G x.
Proof. unfold InGlobal,InResult; lia. Qed.
Lemma global_cell G g k : g<ng (layoutTable G) -> k<8 -> InGlobal G (globalAddress G g+k).
Proof. unfold InGlobal,globalAddress; lia. Qed.
Lemma address_value x : (Z.of_nat x<wordModulus)%Z -> U (address x)=Z.of_nat x.
Proof. intro H; unfold address; rewrite U_W,Z.mod_small; lia. Qed.
Lemma global_offset G g : (Z.of_nat (globalAddress G g)=Z.of_nat (tableAddress G)+globOff (layoutTable G) g)%Z.
Proof. unfold globalAddress,globalStart,resultStart,descriptorEnd,globOff,globBase,resBase,romBase; repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; ring. Qed.
Lemma result_offset G i : (Z.of_nat (resultAddress G i)=Z.of_nat (tableAddress G)+resOff (layoutTable G) i)%Z.
Proof. unfold resultAddress,resultStart,descriptorEnd,resOff,resBase,romBase; repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; ring. Qed.
Print Assumptions layout_word_end.
Print Assumptions global_offset.
End AguaLPhysicalLayout.
