(** The complete copy-back pass publishes exactly the staging-buffer cells
    at each selected declaration-table row, preserving their order. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepBack
 AguaLPrepCopyGeometry AguaLPrepBackFrame.
Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepBack AguaLPrepCopyGeometry AguaLPrepBackFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepBackSource.
Definition BackWorkspace m count:=1+8*U count<wordModulus/\1+8*U count<=Z.of_nat(List.length(words m(tier0 67))).
Theorem source_read m buffer index address:
 readWord(backRecord(W 8)m buffer index)(tier0 200)address=readWord m(tier0 200)address.
Proof. rewrite back_record8;unfold readWord;rewrite AguaLPrepRecordMemory.other_array by discriminate;reflexivity. Qed.
Theorem geometry m buffer count index:BackWorkspace m count->BackWorkspace(backRecord(W 8)m buffer index)count.
Proof. intros[Small Room];split;[exact Small|rewrite back_record8,AguaLPrepRecordMemory.sizes;exact Room]. Qed.
Local Opaque U W add mul set64 readWord recordCopyMemory backRecord.
Theorem single m buffer count index field:BackWorkspace m count->U index<U count->0<=field<8->
 readWord(backRecord(W 8)m buffer index)(tier0 67)(add(recordBase(W 1)index)(W field))=
 readWord m(tier0 200)(add(recordBase buffer index)(W field)).
Proof.
 intros[Small Room]Index Field;rewrite back_record8.
 assert(Base:U(recordBase(W 1)index)=1+8*U index).
 { rewrite(record_base_unsigned(W 1)index count ltac:(lia));rewrite(proj1(proj2 constants));[reflexivity|exact Small]. }
 pose proof(AguaLPrepRecordMemory.written 8 m(tier0 67)(tier0 200)(recordBase(W 1)index)(recordBase buffer index)(W 0)field
   ltac:(discriminate)ltac:(rewrite(proj1 constants),Base;change(1+8*U index+0+8<wordModulus);lia)ltac:(rewrite(proj1 constants),Base;change(1+8*U index+0+8<=Z.of_nat(List.length(words m(tier0 67))));lia)Field)as Written.
 rewrite(proj1 constants),!Z.add_0_r in Written.
 assert(FieldValue:U(W field)=field)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 assert(Address:forall base,W(U base+field)=add base(W field)).
 { intro base;apply U_injective;rewrite U_W,add_unsigned,FieldValue;reflexivity. }
 rewrite !Address in Written;exact Written.
Qed.
Theorem fields n m buffer count index query field:BackWorkspace m count->U index+Z.of_nat n<=U count->
 U index<=U query<U index+Z.of_nat n->0<=field<8->
 readWord(prepBackMemory(W 8)n m buffer index)(tier0 67)(add(recordBase(W 1)query)(W field))=
 readWord m(tier0 200)(add(recordBase buffer query)(W field)).
Proof.
 revert m index query;induction n as[|n IH];intros m index query Geometry End Query Field;[cbn in Query;lia|].
 assert(Small:1+8*U count<wordModulus)by exact(proj1 Geometry).
 assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range count);rewrite Nat2Z.inj_succ in End;lia).
 assert(Inside:U index<U count)by(rewrite Nat2Z.inj_succ in End;lia).
 cbn[prepBackMemory];destruct(Z.eq_dec(U query)(U index))as[Equal|Later].
 - apply U_injective in Equal;subst query.
   rewrite(AguaLPrepBackFrame.outside n(backRecord(W 8)m buffer index)buffer(add index(W 1))(add(recordBase(W 1)index)(W field))).
   + exact(single m buffer count index field Geometry Inside Field).
   + rewrite Next;rewrite Nat2Z.inj_succ in End;lia.
   + left;rewrite(record_field_unsigned(W 1)index field count Inside Field ltac:(rewrite(proj1(proj2 constants));exact Small)),Next,(proj1(proj2 constants));lia.
 - rewrite(IH(backRecord(W 8)m buffer index)(add index(W 1))query(geometry m buffer count index Geometry)
     ltac:(rewrite Next;rewrite Nat2Z.inj_succ in End;lia)
     ltac:(rewrite Next;rewrite Nat2Z.inj_succ in Query;lia)Field).
   apply source_read.
Qed.
End AguaLPrepBackSource.
Print Assumptions AguaLPrepBackSource.fields.
