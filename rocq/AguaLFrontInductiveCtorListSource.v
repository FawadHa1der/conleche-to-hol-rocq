(** Exact strict source list control, retaining constructor-object payloads and punctuation
    state. Each successful branch exposes its real parser continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorList ScanCursorIndCtor
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectListModel.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectListModel.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorListSource.
Definition ctorListLoop b cursor acc want:=successOnly(ScanCursorList.scanListLoop(Nat.eqb 123)ScanCursorIndCtor.scanIndCtor b cursor acc want).
Lemma ctor_list_fuel fuel b cursor acc want:length b-cursor<=fuel->
 successOnly(ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorIndCtor.scanIndCtor fuel b cursor acc want)=ctorListLoop b cursor acc want.
Proof.
 intro Enough;unfold ctorListLoop,ScanCursorList.scanListLoop;rewrite(object_list_enough _ _ _ fuel(length b-cursor)b cursor acc want Enough ltac:(lia));reflexivity.
Qed.
Lemma ctor_list_expand b cursor acc want:
 ctorListLoop b cursor acc want=
 successOnly(ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorIndCtor.scanIndCtor(S(length b))b cursor acc want).
Proof. symmetry;apply ctor_list_fuel;lia. Qed.
Theorem ctor_list_source_close b cursor acc want result ending:
 cursor<length b->ScanCursor.byteAt b cursor=93->ctorListLoop b cursor acc want=Some(result,ending)->
 result=rev acc/\ending=S cursor.
Proof.
 intros Inside Byte Parsed;rewrite ctor_list_expand in Parsed;cbn[ScanCursorList.loopFuel]in Parsed.
 assert(Bound:(cursor<?length b)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Bound,Byte in Parsed.
 cbn[Scan.isWs Nat.eqb]in Parsed;destruct(want&&negb(length acc=?0));[discriminate|].
 cbn[successOnly]in Parsed;injection Parsed as <- <-;auto.
Qed.
Theorem ctor_list_source_skip b cursor acc want result ending:
 cursor<length b->ScanCursor.byteAt b cursor<>93->ScanCursor.byteAt b cursor<>123->
 ctorListLoop b cursor acc want=Some(result,ending)->exists nextWant,
 ctorListLoop b(S cursor)acc nextWant=Some(result,ending).
Proof.
 intros Inside NotClose NotObject Parsed;rewrite ctor_list_expand in Parsed;cbn[ScanCursorList.loopFuel]in Parsed.
 assert(Bound:(cursor<?length b)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Bound in Parsed.
 destruct(Scan.isWs(ScanCursor.byteAt b cursor))eqn:Ws.
 - exists want;rewrite ctor_list_fuel in Parsed by lia;exact Parsed.
 - assert(Close:(ScanCursor.byteAt b cursor=?93)=false)by(apply Nat.eqb_neq;exact NotClose);rewrite Close in Parsed.
   destruct(ScanCursor.byteAt b cursor=?44)eqn:Comma.
   + destruct want;[discriminate|exists true;rewrite ctor_list_fuel in Parsed by lia;exact Parsed].
   + assert(Object:(123=?ScanCursor.byteAt b cursor)=false)by(apply Nat.eqb_neq;lia);rewrite Object in Parsed;discriminate.
Qed.
Theorem ctor_list_source_object b cursor acc want result ending:
 cursor<length b->ScanCursor.byteAt b cursor=123->ctorListLoop b cursor acc want=Some(result,ending)->
 exists record endpoint,ScanCursorIndCtor.scanIndCtor b cursor=Success record endpoint/\cursor<endpoint/\
 ctorListLoop b endpoint(record::acc)false=Some(result,ending).
Proof.
 intros Inside Byte Parsed;rewrite ctor_list_expand in Parsed;cbn[ScanCursorList.loopFuel]in Parsed.
 assert(Bound:(cursor<?length b)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Bound,Byte in Parsed.
 cbn[Scan.isWs Nat.eqb]in Parsed;destruct want;cbn[negb]in Parsed;[|discriminate].
 destruct(ScanCursorIndCtor.scanIndCtor b cursor)as[record endpoint|tag position]eqn:Child;[|discriminate].
 destruct(cursor<?endpoint)eqn:Progress;[|discriminate].
 apply Nat.ltb_lt in Progress.
 change(successOnly(ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorIndCtor.scanIndCtor(length b)b endpoint(record::acc)false)=Some(result,ending))in Parsed.
 rewrite ctor_list_fuel in Parsed by lia.
 exists record,endpoint;repeat split;assumption.
Qed.
End AguaLFrontInductiveCtorListSource.
Print Assumptions AguaLFrontInductiveCtorListSource.ctor_list_source_object.
