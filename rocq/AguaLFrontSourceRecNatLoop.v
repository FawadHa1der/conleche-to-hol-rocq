(** Successful upstream numeric-list traversal constructs the permissive
    actual payload-reader traversal and its exact first-two source values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontRecNatCode AguaLFrontRecNatBody
 AguaLFrontRecNatNumber AguaLFrontRecNatLoop AguaLFrontReadNatValue
 AguaLFrontSourceRecNatState AguaLFrontSourceRecNatStep AguaLFrontSourcePayloadNatural AguaLFrontSourceNatListWords
 Scan ScanCursor ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorNatList ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontRecNatCode AguaLFrontRecNatBody AguaLFrontRecNatNumber
 AguaLFrontRecNatLoop AguaLFrontReadNatValue AguaLFrontSourceRecNatState AguaLFrontSourceRecNatStep
 AguaLFrontSourcePayloadNatural AguaLFrontSourceNatListWords ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecNatLoop.
Local Opaque word byte U W add eqb readNatValue recNatBodyModel recNatNumberModel recNatSaved.
Theorem rec_nat_source_loop fuel m:
 Z.of_nat(List.length(bytes m 243))<wordModulus->forall i acc want values ending s,
 RecSourceState m i acc s->(0<i /\ List.length acc<=i)%nat->
 ScanCursorNatList.loopFuel fuel(frontInput m)i acc want=Success values ending->
 exists a b last,recNatFuel fuel s=Some([W(Z.of_nat ending);a;b],last) /\ FirstTwo values a b.
Proof.
 intro Size;induction fuel as[|fuel IH];intros i acc want values ending s Frame Count Read;[discriminate|].
 cbn[ScanCursorNatList.loopFuel]in Read.
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 pose proof Frame as[Heap Cursor Stored Related].
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(rec_body_source m i s Heap Cursor Size Inside)as Body.
 set(ready:=setLoc s 4(W(Z.of_nat(ScanCursor.byteAt(frontInput m)i))))in *.
 assert(Ready:RecSourceState m i acc ready)by(apply rec_source_byte;exact Frame).
 assert(ReadyCursor:locals ready 0%nat=W(Z.of_nat i))by exact Cursor.
 cbn[recNatFuel];rewrite Body;cbn zeta.
 destruct(Scan.isWs(ScanCursor.byteAt(frontInput m)i))eqn:Whitespace.
 - destruct(whitespace_not_digit _ Whitespace)as[Close Digit];rewrite Close,Digit.
   apply IH with(i:=Datatypes.S i)(acc:=acc)(want:=want);[|lia|exact Read].
   pose proof(rec_source_increment _ _ _ _ Ready)as Next;rewrite ReadyCursor,natural_increment in Next;exact Next.
 - destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)93)eqn:Close.
   + destruct(want&&negb(Nat.eqb(List.length acc)0));[discriminate|].
     injection Read as Values End;subst values ending.
     exists(locals s 2%nat),(locals s 3%nat),ready;split;[reflexivity|exact Related].
   + destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)44)eqn:Comma.
     * destruct want;[discriminate|].
       apply Nat.eqb_eq in Comma;rewrite Comma;change(Scan.isDigit 44)with false.
       apply IH with(i:=Datatypes.S i)(acc:=acc)(want:=true);[|lia|exact Read].
       pose proof(rec_source_increment _ _ _ _ Ready)as Next;rewrite ReadyCursor,natural_increment in Next;exact Next.
     * destruct(Scan.isDigit(ScanCursor.byteAt(frontInput m)i))eqn:Digit;[|discriminate].
       destruct want;cbn[negb]in Read;[|discriminate].
       destruct(Nat.eqb(ScanCursorNumber.numEnd(frontInput m)i)i)eqn:Empty;[discriminate|].
       destruct(Nat.ltb i(ScanCursorNumber.numEnd(frontInput m)i))eqn:Progress;[|discriminate].
       apply Nat.eqb_neq in Empty;apply Nat.ltb_lt in Progress.
       pose proof(ScanCursorNatList.number_bounds _ _ Inside Empty)as Bounds.
       fold ready;rewrite(rec_number_source m i ready ltac:(exact Heap)ltac:(exact Cursor)Size Inside Empty).
       apply IH with(i:=ScanCursorNumber.numEnd(frontInput m)i)(acc:=ScanCursorWord.readNatAt(frontInput m)i(ScanCursorNumber.numEnd(frontInput m)i)::acc)(want:=false);
       [|cbn[List.length];lia|exact Read].
       apply rec_source_saved with(i:=i);[exact Ready|lia|].
       apply(natural_payload m(i-1)i _ _ Size ltac:(lia)).
       unfold ScanCursorObjectReaders.natural;rewrite(proj2(Nat.eqb_neq _ _)Empty);reflexivity.
Qed.
End AguaLFrontSourceRecNatLoop.
Print Assumptions AguaLFrontSourceRecNatLoop.rec_nat_source_loop.
