(** Full actual object-list value agrees with the direct source list parser,
    including opening rejection, input exhaustion and all nested failures. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontByteGuard
 AguaLFrontDeclTotal AguaLFrontObjectListLoop AguaLFrontObjectListInvocation AguaLFrontSourceByteGuard
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel AguaLFrontSourceObjectListState
 AguaLFrontSourceObjectListLoop AguaLFrontSourceSubEnd ScanTypes ScanCursor ScanCursorResult ScanCursorList.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontByteGuard
 AguaLFrontDeclTotal AguaLFrontObjectListLoop AguaLFrontObjectListInvocation AguaLFrontSourceByteGuard
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords AguaLFrontSourceObjectListModel AguaLFrontSourceObjectListState
 AguaLFrontSourceObjectListLoop AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectListValue.
Local Opaque word byte U W objectListFuel.
Theorem object_list_value_source A m value reader index:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->ObjectReaderSource A m value reader->
 objectListValue value m index=
 W(Z.of_nat(readerEnd(ScanCursorList.scanList(Nat.eqb 123)reader(frontInput m)(Z.to_nat(U index))))).
Proof.
 intros Size Reader;unfold objectListValue,ScanCursorList.scanList.
 change(W 91)with(W(Z.of_nat 91));rewrite byte_guard_source by(unfold wordModulus in *;lia).
 set(i:=Z.to_nat(U index)).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)91)eqn:Opening;[|reflexivity].
 assert(Inside:(i<List.length(frontInput m))%nat).
 { destruct(lt_dec i(List.length(frontInput m)));[assumption|].
   unfold ScanCursor.byteAt in Opening;rewrite nth_overflow in Opening by lia;discriminate. }
 assert(Frame:ObjectListFrame m(Datatypes.S i)0 true(objectListInitial m index)).
 { constructor;try reflexivity;cbn[objectListInitial setLoc locals Nat.eqb].
   rewrite <-(W_U index),<-Index;apply natural_increment. }
 assert(Enough:(List.length(frontInput m)-Datatypes.S i<=objectListCount m index)%nat).
 { unfold objectListCount,declRemaining;rewrite(object_cursor _ _ _ _ _ Frame),word_constant_value by lia.
   assert(Bound:(List.length(frontInput m)-Datatypes.S i<=Z.to_nat(wordModulus-Z.of_nat(Datatypes.S i)))%nat).
   { apply Nat2Z.inj_le;rewrite Nat2Z.inj_sub by lia;rewrite Z2Nat.id by lia;lia. }
   lia. }
 destruct(object_list_total(objectListCount m index)value(objectListInitial m index)
  ltac:(unfold objectListCount;lia))as[q[last Model]].
 rewrite Model;change(objectSignalEnd q=W(Z.of_nat(readerEnd(ScanCursorList.scanListLoop(Nat.eqb 123)reader(frontInput m)(Datatypes.S i)[]true)))).
 destruct(object_list_fuel_source A m value reader(objectListCount m index)Size Reader
  (objectListInitial m index)(Datatypes.S i)[]true q last Frame ltac:(lia)ltac:(cbn;lia)Model)as[endpoint[Source Result]].
 rewrite Result,(object_source_readout A reader(objectListCount m index)(frontInput m)(Datatypes.S i)[]true endpoint Source).
 unfold ScanCursorList.scanListLoop.
 rewrite(object_list_enough A(Nat.eqb 123)reader(objectListCount m index)
  (List.length(frontInput m)-Datatypes.S i)(frontInput m)(Datatypes.S i)[]true Enough ltac:(lia));reflexivity.
Qed.
End AguaLFrontSourceObjectListValue.
Print Assumptions AguaLFrontSourceObjectListValue.object_list_value_source.
