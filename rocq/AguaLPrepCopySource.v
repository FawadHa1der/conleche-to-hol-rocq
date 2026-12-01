(** Every copied row is read from the original selector and original
    declaration arena, in its exact published output position. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepCopy
 AguaLPrepCopyGeometry AguaLPrepCopyFrame AguaLFrontDeclPushGeometry.
Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepCopy
 AguaLPrepCopyGeometry AguaLFrontDeclPushGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepCopySource.
Theorem source_read m out buffer index address:
 readWord(copyRecord(W 8)m out buffer index)(tier0 67)address=readWord m(tier0 67)address.
Proof. rewrite copy_record8;unfold readWord;rewrite AguaLPrepRecordMemory.other_array by discriminate;reflexivity. Qed.
Local Opaque U W add mul set64 readWord recordCopyMemory copyRecord.
Theorem fields n m out buffer count index query field:
 CopyWorkspace m out buffer count->U index+Z.of_nat n<=U count->
 U index<=U query<U index+Z.of_nat n->0<=field<8->
 readWord(prepCopyMemory(W 8)n m out buffer index)(tier0 200)(add(recordBase buffer query)(W field))=
 readWord m(tier0 67)(declField(readWord m(tier0 200)(add out query))field).
Proof.
 revert m index query;induction n as[|n IH];intros m index query Geometry End Query Field;[cbn in Query;lia|].
 assert(Small:U buffer+8*U count<wordModulus)by exact(proj1(proj2 Geometry)).
 assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range count);rewrite Nat2Z.inj_succ in End;lia).
 assert(Inside:U index<U count)by(rewrite Nat2Z.inj_succ in End;lia).
 cbn[prepCopyMemory];destruct(Z.eq_dec(U query)(U index))as[Equal|Later].
 - apply U_injective in Equal;subst query.
   rewrite(AguaLPrepCopyFrame.outside n(copyRecord(W 8)m out buffer index)out buffer(add index(W 1))(add(recordBase buffer index)(W field))).
   + exact(copy_record_field m out buffer count index field Geometry Inside Field).
   + rewrite Next;rewrite Nat2Z.inj_succ in End;lia.
   + left;rewrite(record_field_unsigned buffer index field count Inside Field Small),Next;lia.
 - set(changed:=copyRecord(W 8)m out buffer index).
   pose proof(IH changed(add index(W 1))query(copy_record_geometry m out buffer count index Geometry)
     ltac:(rewrite Next;rewrite Nat2Z.inj_succ in End;lia)
     ltac:(rewrite Next;rewrite Nat2Z.inj_succ in Query;lia)Field)as Written.
   assert(Selector:readWord changed(tier0 200)(add out query)=readWord m(tier0 200)(add out query)).
   { exact(AguaLPrepCopyFrame.selectors 1 m out buffer count index query Geometry ltac:(change(U index+1<=U count);lia)ltac:(lia)). }
   rewrite Selector in Written;rewrite Written.
   unfold changed;apply source_read.
Qed.
End AguaLPrepCopySource.
Print Assumptions AguaLPrepCopySource.fields.
