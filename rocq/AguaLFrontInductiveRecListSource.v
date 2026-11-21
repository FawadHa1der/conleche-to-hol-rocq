(** Exact strict source list control, retaining recursor payloads and punctuation
    state. Each successful branch exposes its real parser continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorList ScanCursorIndRec
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectListModel.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectListModel.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecListSource.
Definition recListLoop b cursor acc want:=successOnly(ScanCursorList.scanListLoop(Nat.eqb 123)ScanCursorIndRec.scanIndRec b cursor acc want).
Lemma rec_list_fuel fuel b cursor acc want:length b-cursor<=fuel->
 successOnly(ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorIndRec.scanIndRec fuel b cursor acc want)=recListLoop b cursor acc want.
Proof.
 intro Enough;unfold recListLoop,ScanCursorList.scanListLoop;rewrite(object_list_enough _ _ _ fuel(length b-cursor)b cursor acc want Enough ltac:(lia));reflexivity.
Qed.
Lemma rec_list_expand b cursor acc want:
 recListLoop b cursor acc want=
 successOnly(ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorIndRec.scanIndRec(S(length b))b cursor acc want).
Proof. symmetry;apply rec_list_fuel;lia. Qed.
Theorem rec_list_source_close b cursor acc want result ending:
 cursor<length b->ScanCursor.byteAt b cursor=93->recListLoop b cursor acc want=Some(result,ending)->
 result=rev acc/\ending=S cursor.
Proof.
 intros Inside Byte Parsed;rewrite rec_list_expand in Parsed;cbn[ScanCursorList.loopFuel]in Parsed.
 assert(Bound:(cursor<?length b)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Bound,Byte in Parsed.
 cbn[Scan.isWs Nat.eqb]in Parsed;destruct(want&&negb(length acc=?0));[discriminate|].
 cbn[successOnly]in Parsed;injection Parsed as <- <-;auto.
Qed.
Theorem rec_list_source_skip b cursor acc want result ending:
 cursor<length b->ScanCursor.byteAt b cursor<>93->ScanCursor.byteAt b cursor<>123->
 recListLoop b cursor acc want=Some(result,ending)->exists nextWant,
 recListLoop b(S cursor)acc nextWant=Some(result,ending).
Proof.
 intros Inside NotClose NotObject Parsed;rewrite rec_list_expand in Parsed;cbn[ScanCursorList.loopFuel]in Parsed.
 assert(Bound:(cursor<?length b)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Bound in Parsed.
 destruct(Scan.isWs(ScanCursor.byteAt b cursor))eqn:Ws.
 - exists want;rewrite rec_list_fuel in Parsed by lia;exact Parsed.
 - assert(Close:(ScanCursor.byteAt b cursor=?93)=false)by(apply Nat.eqb_neq;exact NotClose);rewrite Close in Parsed.
   destruct(ScanCursor.byteAt b cursor=?44)eqn:Comma.
   + destruct want;[discriminate|exists true;rewrite rec_list_fuel in Parsed by lia;exact Parsed].
   + assert(Object:(123=?ScanCursor.byteAt b cursor)=false)by(apply Nat.eqb_neq;lia);rewrite Object in Parsed;discriminate.
Qed.
Theorem rec_list_source_object b cursor acc want result ending:
 cursor<length b->ScanCursor.byteAt b cursor=123->recListLoop b cursor acc want=Some(result,ending)->
 exists record endpoint,ScanCursorIndRec.scanIndRec b cursor=Success record endpoint/\cursor<endpoint/\
 recListLoop b endpoint(record::acc)false=Some(result,ending).
Proof.
 intros Inside Byte Parsed;rewrite rec_list_expand in Parsed;cbn[ScanCursorList.loopFuel]in Parsed.
 assert(Bound:(cursor<?length b)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Bound,Byte in Parsed.
 cbn[Scan.isWs Nat.eqb]in Parsed;destruct want;cbn[negb]in Parsed;[|discriminate].
 destruct(ScanCursorIndRec.scanIndRec b cursor)as[record endpoint|tag position]eqn:Child;[|discriminate].
 destruct(cursor<?endpoint)eqn:Progress;[|discriminate].
 apply Nat.ltb_lt in Progress.
 change(successOnly(ScanCursorList.loopFuel(Nat.eqb 123)ScanCursorIndRec.scanIndRec(length b)b endpoint(record::acc)false)=Some(result,ending))in Parsed.
 rewrite rec_list_fuel in Parsed by lia.
 exists record,endpoint;repeat split;assumption.
Qed.
End AguaLFrontInductiveRecListSource.
Print Assumptions AguaLFrontInductiveRecListSource.rec_list_source_object.
