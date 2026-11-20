(** The complete physical hints scanner returns the exact source success
    endpoint or rejection zero, with only the physical word-size bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSkipCode
 AguaLFrontHintsCode AguaLFrontSourceQuotedNatGuard AguaLFrontSourceByteGuard AguaLFrontSourceHintsNumber
 AguaLFrontSourceHintsObject AguaLFrontSourceHintsLiterals AguaLFrontSourceSkip AguaLFrontSourceSubEnd
 Scan ScanCursor ScanCursorNumber ScanCursorKey ScanCursorValue ScanCursorResult ScanFastKey ScanCursorHints.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSkipCode
 AguaLFrontHintsCode AguaLFrontSourceQuotedNatGuard AguaLFrontSourceByteGuard AguaLFrontSourceHintsNumber
 AguaLFrontSourceHintsObject AguaLFrontSourceHintsLiterals AguaLFrontSourceSkip AguaLFrontSourceSubEnd.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHints.
Definition hintsEndpoint b i:=if Nat.eqb(ScanCursor.byteAt b i)34 then hintsChoice b i else
 if Nat.eqb(ScanCursor.byteAt b i)123 then hintsObject b(ScanCursor.skipWs b(i+1))else O.
Lemma hints_endpoint_source b i:hintsEndpoint b i=readerEnd(ScanCursorHints.scanHints b i).
Proof.
 unfold hintsEndpoint,ScanCursorHints.scanHints.
 destruct(Nat.eqb(ScanCursor.byteAt b i)34).
 - unfold hintsChoice;repeat match goal with|-context[if ?test then _ else _]=>destruct test end;reflexivity.
 - destruct(Nat.eqb(ScanCursor.byteAt b i)123);[|reflexivity].
   unfold hintsObject;set(p:=ScanCursor.skipWs b(i+1)).
   destruct(Nat.eqb(ScanCursor.byteAt b p)34);cbn[negb readerEnd];[|reflexivity].
   destruct(Nat.eqb(ScanCursorKey.keyEnd b(p+1))0);[reflexivity|].
   destruct(ScanFastKey.keyAt b p(ScanCursorKey.keyEnd b(p+1)-(p+1)));try reflexivity.
   unfold hintsNumber;repeat match goal with|-context[if ?test then _ else _]=>destruct test end;reflexivity.
Qed.
Local Opaque word byte U W add hintsChoice hintsObject.
Theorem hints_source m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 hintsValue m index=W(Z.of_nat(readerEnd(ScanCursorHints.scanHints(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;rewrite <-hints_endpoint_source;unfold hintsValue,hintsEndpoint;rewrite quote_at_source by exact Size.
 set(b:=frontInput m);set(i:=Z.to_nat(U index)).
 assert(Length:List.length b=List.length(bytes m 243))by(unfold b,frontInput;apply length_map).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Inside:forall n,(0<n)%nat ->Nat.eqb(ScanCursor.byteAt b i)n=true ->(i<List.length b)%nat).
 { intros n Positive Byte;destruct(lt_dec i(List.length b));[assumption|].
   unfold ScanCursor.byteAt in Byte;rewrite nth_overflow in Byte by lia;apply Nat.eqb_eq in Byte;lia. }
 destruct(Nat.eqb(ScanCursor.byteAt b i)34)eqn:Quote.
 - apply hints_choice_source;[exact Size|pose proof(Inside 34%nat ltac:(lia)Quote);lia].
 - change(W 123)with(W(Z.of_nat 123));rewrite byte_guard_source by(unfold wordModulus in *;lia).
   fold b i;destruct(Nat.eqb(ScanCursor.byteAt b i)123)eqn:Brace;[|reflexivity].
   pose proof(Inside 123%nat ltac:(lia)Brace)as Before.
   rewrite hints_obj_source by exact Size;unfold whitespaceClasses;rewrite skip_source by exact Size.
   assert(Start:U(add index(W 1))=Z.of_nat(i+1)).
   { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by(pose proof(U_range index);lia);lia. }
   rewrite Start,Nat2Z.id;change whitespaceByte with Scan.isWs.
   assert(Bound:0<=Z.of_nat(ScanCursor.skip Scan.isWs(frontInput m)(i+1))<wordModulus).
   { destruct(ScanCursor.skip_bounds Scan.isWs b(i+1))as[Low High];rewrite Nat.max_r in High by lia;fold b;lia. }
   rewrite(word_constant_value _ Bound),Nat2Z.id;reflexivity.
Qed.
End AguaLFrontSourceHints.
Print Assumptions AguaLFrontSourceHints.hints_source.
