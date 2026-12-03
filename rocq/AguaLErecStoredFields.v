(** Source-only follow-up, outside the frozen installation-preservation
    cohort. Read the actual allocated records back as ordered field vectors.
    This is the physical input to declaration denotation, not yet a proof
    that the name/expression graphs retain their semantic interpretation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLBceState.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaWriteRecordValue.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLErecCiWrites.
From ConLeche Require Import AguaLErecVgReadback.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory
 AguaLArenaWriteRecordValue AguaLDlpCopy AguaLErecCiWrites AguaLErecVgReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecStoredFields.
Definition recordWords m pointer width:=
 map(fun offset=>readWord m(tier0 136)(add pointer(W(Z.of_nat offset))))(seq 0 width).
Definition constantFields m index kind slice amount:=
 [kind;mask32(declWord m index 2);slice;amount;mask32(declWord m index 5);
  mask32(declWord m index 6);hintCode(declWord m index 7);declWord m index 8].
Definition groupFields m pointer kind:=
 [kind;readWord m(tier0 136)(add pointer(W 1));
  readWord m(tier0 136)(add pointer(W 2));readWord m(tier0 136)(add pointer(W 3));
  readWord m(tier0 136)(add pointer(W 4));readWord m(tier0 136)(add pointer(W 5))].
Local Opaque U W add readWord set64.
Lemma address pointer bound offset:0<=offset<bound->U pointer+bound<wordModulus->
 U(add pointer(W offset))=U pointer+offset.
Proof.
 intros Offset Small;pose proof(U_range pointer).
 rewrite add_unsigned,U_W,(Z.mod_small offset wordModulus)by lia.
 apply Z.mod_small;lia.
Qed.
Theorem constant_record m pointer index kind slice amount:
 U pointer+8<wordModulus->
 U pointer+8<=Z.of_nat(List.length(words m(tier0 136)))->
 recordWords(ciMemory m pointer index kind slice amount)pointer 8=
 constantFields m index kind slice amount.
Proof.
 intros Small Room;pose proof(U_range pointer).
 assert(Address:forall offset,0<=offset<8->U(add pointer(W offset))=U pointer+offset).
 { intros;apply(address pointer 8);assumption. }
 unfold recordWords,constantFields,ciMemory;cbn[seq map Z.of_nat].
 rewrite add_zero.
 repeat f_equal.
 all:repeat first[
  rewrite read_word_set64_index by
   (intro Same;apply(f_equal U)in Same;repeat rewrite Address in Same by lia;lia)
 |rewrite read_word_here by
   (unfold bound;rewrite ?size_set64;apply Z.ltb_lt;try rewrite Address by lia;lia)].
 all:reflexivity.
Qed.
Theorem group_record m base pointer kind:
 U base+6<wordModulus->
 U base+6<=Z.of_nat(List.length(words m(tier0 136)))->
 recordWords(frozenMemory m base pointer kind)base 6=groupFields m pointer kind.
Proof.
 intros Small Room;pose proof(U_range base).
 assert(Address:forall offset,0<=offset<6->U(add base(W offset))=U base+offset).
 { intros;apply(address base 6);assumption. }
 unfold recordWords,groupFields,frozenMemory;cbn[seq map Z.of_nat fold_left].
 rewrite add_zero.
 repeat apply (@f_equal2 word (list word) (list word) (@cons word)).
 all:repeat first[
  rewrite read_word_set64_index by
   (intro Same;apply(f_equal U)in Same;repeat rewrite Address in Same by lia;lia)
 |rewrite read_word_here by
   (unfold bound;rewrite ?size_set64;apply Z.ltb_lt;try rewrite Address by lia;lia)].
 all:reflexivity.
Qed.
Definition valueGroupFields source index kind slice amount:=
 [kind;mask32(declWord source index 2);slice;amount;mask32(declWord source index 5);
  mask32(declWord source index 6)].
Lemma record_frame before after pointer width:
 U pointer+Z.of_nat width<wordModulus->
 (forall query,U query<U pointer+Z.of_nat width->
  readWord after(tier0 136)query=readWord before(tier0 136)query)->
 recordWords after pointer width=recordWords before pointer width.
Proof.
 intros Small Reads;unfold recordWords;apply map_ext_in.
 intros offset Within;apply in_seq in Within;apply Reads.
 rewrite(address pointer(Z.of_nat width)(Z.of_nat offset))by lia;lia.
Qed.
Lemma group_frame before after pointer kind:
 (forall query,readWord after(tier0 136)query=readWord before(tier0 136)query)->
 groupFields after pointer kind=groupFields before pointer kind.
Proof. intro Reads;unfold groupFields;repeat rewrite Reads;reflexivity. Qed.
Lemma group_from_constant source record pointer index ciKind vgKind slice amount:
 recordWords record pointer 8=constantFields source index ciKind slice amount->
 groupFields record pointer vgKind=valueGroupFields source index vgKind slice amount.
Proof.
 intro Fields;unfold recordWords,constantFields in Fields;cbn[seq map Z.of_nat]in Fields.
 pose proof(f_equal(fun values=>nth 1 values(W 0))Fields)as Name.
 pose proof(f_equal(fun values=>nth 2 values(W 0))Fields)as Slice.
 pose proof(f_equal(fun values=>nth 3 values(W 0))Fields)as Amount.
 pose proof(f_equal(fun values=>nth 4 values(W 0))Fields)as TypeValue.
 pose proof(f_equal(fun values=>nth 5 values(W 0))Fields)as Value.
 cbn[nth]in Name,Slice,Amount,TypeValue,Value.
 change(readWord record(tier0 136)(add pointer(W 1))=mask32(declWord source index 2))in Name.
 change(readWord record(tier0 136)(add pointer(W 2))=slice)in Slice.
 change(readWord record(tier0 136)(add pointer(W 3))=amount)in Amount.
 change(readWord record(tier0 136)(add pointer(W 4))=mask32(declWord source index 5))in TypeValue.
 change(readWord record(tier0 136)(add pointer(W 5))=mask32(declWord source index 6))in Value.
 unfold groupFields,valueGroupFields;rewrite Name,Slice,Amount,TypeValue,Value;reflexivity.
Qed.
End AguaLErecStoredFields.
Print Assumptions AguaLErecStoredFields.constant_record.
Print Assumptions AguaLErecStoredFields.group_record.
