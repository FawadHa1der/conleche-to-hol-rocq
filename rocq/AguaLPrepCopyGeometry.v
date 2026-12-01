(** The allocated record-copy buffer has eight cells per source row. These
    bounds keep record and field arithmetic exact in 64-bit words. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepCopy AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry.
Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepCopy AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepCopyGeometry.
Definition recordBase base index:=add base(mul(W 8)index).
Definition CopyWorkspace m out buffer count:=
 U out+U count<=U buffer/\U buffer+8*U count<wordModulus/\
 U buffer+8*U count<=Z.of_nat(List.length(words m(tier0 200))).
Local Opaque U W add mul set64 readWord recordCopyMemory.
Theorem constants:U(W 0)=0/\U(W 1)=1/\U(W 8)=8.
Proof. repeat split;rewrite U_W;reflexivity. Qed.
Theorem record_base_unsigned base index total:U index<=U total->U base+8*U total<wordModulus->
 U(recordBase base index)=U base+8*U index.
Proof.
 intros Index Small;unfold recordBase;rewrite add_unsigned,mul_unsigned,(proj2(proj2 constants)).
 assert(Product:(8*U index)mod wordModulus=8*U index)by(apply Z.mod_small;pose proof(U_range base);pose proof(U_range index);lia).
 rewrite Product,Z.mod_small;pose proof(U_range base);pose proof(U_range index);lia.
Qed.
Theorem record_field_unsigned base index field total:U index<U total->0<=field<8->U base+8*U total<wordModulus->
 U(add(recordBase base index)(W field))=U base+8*U index+field.
Proof.
 intros Index Field Small;rewrite add_unsigned,(record_base_unsigned base index total ltac:(lia)Small),U_W.
 rewrite(Z.mod_small field wordModulus)by(unfold wordModulus;lia).
 rewrite Z.mod_small;pose proof(U_range base);pose proof(U_range index);lia.
Qed.
Theorem record_origin index:recordBase(W 1)index=declRowBase index.
Proof. unfold recordBase,declRowBase;apply U_injective;rewrite !add_unsigned,!mul_unsigned,(Z.mul_comm(U(W 8))(U index));reflexivity. Qed.
Theorem copy_record8 m out buffer index:
 copyRecord(W 8)m out buffer index=recordCopyMemory 8 m(tier0 200)(tier0 67)
 (recordBase buffer index)(recordBase(W 1)(readWord m(tier0 200)(add out index)))(W 0).
Proof. unfold copyRecord;rewrite(proj2(proj2 constants));reflexivity. Qed.
Theorem copy_record_geometry m out buffer count index:CopyWorkspace m out buffer count->
 CopyWorkspace(copyRecord(W 8)m out buffer index)out buffer count.
Proof. intros[Separate[Small Room]];split;[exact Separate|split;[exact Small|rewrite copy_record8,AguaLPrepRecordMemory.sizes;exact Room]]. Qed.
Theorem copy_record_field m out buffer count index field:
 CopyWorkspace m out buffer count->U index<U count->0<=field<8->
 readWord(copyRecord(W 8)m out buffer index)(tier0 200)(add(recordBase buffer index)(W field))=
 readWord m(tier0 67)(declField(readWord m(tier0 200)(add out index))field).
Proof.
 intros[Separate[Small Room]]Index Field.
 rewrite copy_record8.
 pose proof(record_base_unsigned buffer index count ltac:(lia)Small)as Base.
 pose proof(AguaLPrepRecordMemory.written 8 m(tier0 200)(tier0 67)(recordBase buffer index)
   (recordBase(W 1)(readWord m(tier0 200)(add out index)))(W 0)field ltac:(discriminate)
   ltac:(rewrite(proj1 constants),Base;change(U buffer+8*U index+0+8<wordModulus);lia)ltac:(rewrite(proj1 constants),Base;change(U buffer+8*U index+0+8<=Z.of_nat(List.length(words m(tier0 200))));lia)Field)as Written.
 rewrite(proj1 constants),!Z.add_0_r,record_origin in Written.
 assert(FieldValue:U(W field)=field)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 assert(Address:forall base,W(U base+field)=add base(W field)).
 { intro base;apply U_injective;rewrite U_W,add_unsigned,FieldValue;reflexivity. }
 rewrite !Address in Written;rewrite record_origin;exact Written.
Qed.
End AguaLPrepCopyGeometry.
Print Assumptions AguaLPrepCopyGeometry.copy_record_field.
