(** Actual full declaration-validator value, including opening rejection and
    derived finite termination, equals the direct source object's endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontByteGuard
 AguaLFrontDeclProgress AguaLFrontDeclTotal AguaLFrontDeclLoop AguaLFrontDeclInvocation AguaLFrontDeclUniform
 AguaLFrontSourceDeclMember AguaLFrontSourceDeclFields AguaLFrontSourceDeclLoop AguaLFrontSourceByteGuard
 AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd ScanCursor ScanTypes ScanCursorResult ScanCursorObject.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontByteGuard
 AguaLFrontDeclProgress AguaLFrontDeclTotal AguaLFrontDeclLoop AguaLFrontDeclInvocation AguaLFrontDeclUniform
 AguaLFrontSourceDeclMember AguaLFrontSourceDeclFields AguaLFrontSourceDeclLoop AguaLFrontSourceByteGuard
 AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclValue.
Local Opaque word byte U W declRemaining declLoopFuel.
Theorem decl_value_source State m reader fields(source:Key->option(Slot State))required initial index:
 DeclFieldsSource m reader fields source->DeclSlotProgress reader fields m->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(required<2048)%nat->
 declValue reader fields(Z.of_nat required)m index=
 [W(Z.of_nat(readerEnd(scanObject source required initial(frontInput m)(Z.to_nat(U index)))))].
Proof.
 intros Fields Progress Size Required;unfold declValue,scanObject.
 change(W 123)with(W(Z.of_nat 123));rewrite byte_guard_source by(unfold wordModulus in *;lia).
 set(i:=Z.to_nat(U index)).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)123)eqn:Opening;[|reflexivity].
 assert(Inside:(i<List.length(frontInput m))%nat).
 { destruct(lt_dec i(List.length(frontInput m)));[assumption|].
   unfold ScanCursor.byteAt in Opening;rewrite nth_overflow in Opening by lia;discriminate. }
 assert(Frame:DeclState m(Datatypes.S i)true 0(declInitial m index)).
 { constructor;try reflexivity;cbn[declInitial setLoc locals Nat.eqb].
   rewrite <-(W_U index),<-Index;apply natural_increment. }
 destruct(decl_loop_total(declCount m index)reader fields(Z.of_nat required)m(declInitial m index)
  Size Progress eq_refl ltac:(unfold declCount;lia))as[values[last Model]].
 rewrite Model;exact(decl_loop_source State m reader fields source required(declCount m index)
 Fields Size Required(declInitial m index)(Datatypes.S i)true 0 initial values last Frame ltac:(lia)ltac:(lia)Model).
Qed.
Theorem decl_word_source State m reader fields(source:Key->option(Slot State))required initial index:
 DeclFieldsSource m reader fields source->DeclSlotProgress reader fields m->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(required<2048)%nat->
 declWordValue reader fields(Z.of_nat required)m index=
 W(Z.of_nat(readerEnd(scanObject source required initial(frontInput m)(Z.to_nat(U index))))).
Proof.
 intros Fields Progress Size Required;unfold declWordValue;rewrite(decl_value_source State m reader fields source required initial index Fields Progress Size Required);reflexivity.
Qed.
End AguaLFrontSourceDeclValue.
Print Assumptions AguaLFrontSourceDeclValue.decl_word_source.
