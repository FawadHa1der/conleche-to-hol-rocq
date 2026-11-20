(** Factor the actual direct source line loop through the verified member
    prefix, preserving typed payloads and index values. Errors project to the
    emitted scanner's zero-endpoint result in later correspondence lemmas. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorLineControl
 AguaLFrontSourceMemberView AguaLFrontSourceObjectPrefix AguaLFrontSourceLineClose.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceMemberView
 AguaLFrontSourceObjectPrefix AguaLFrontSourceLineClose.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLinePrefix.
Definition finishLineMember(readers:Key->option(Bytes->nat->Result LinePayload))fuel
 b kind index pl view:option(LineRec*nat):=match view with
 |MemberBad=>None
 |MemberClose position want=>successOnly(lineCloseSource position want kind index pl)
 |MemberField position key value=>match Scan.indexKey key with
 |Some ik=>if negb(kind=?0)then None else
 let endpoint:=ScanCursorNumber.numEnd b value in
 if endpoint=?value then None else
 if position<?endpoint then successOnly(ScanCursorLineControl.loopFuel readers fuel b endpoint false
 (ScanCursorLineControl.kind ik)(ScanCursorWord.readNatAt b value endpoint)pl)else None
 |None=>match readers key with
 |None=>None
 |Some parse=>if negb(isAbsent pl)then None else
 match parse b value with
 |Failure _ _=>None
 |Success payload endpoint=>if position<?endpoint then
 successOnly(ScanCursorLineControl.loopFuel readers fuel b endpoint false kind index payload)else None end end end end.
Definition throughLineMember readers fuel b i want kind index pl:=match viewFuel fuel b i want with
 |None=>None|Some(view,remaining)=>finishLineMember readers remaining b kind index pl view end.
Lemma quote_line_finish readers fuel b i want kind index pl:
 finishLineMember readers fuel b kind index pl(quoteView b i want)=
 successOnly(
 if negb want then Failure expectedComma i else
 let ending:=ScanCursorKey.keyEnd b(i+1)in let value:=ScanCursorValue.valueAt b i ending in
 if ending=?0 then Failure expectedKey i else if value=?i then Failure expectedColon i else
 let key:=ScanFastKey.keyAt b i(ending-(i+1))in
 match Scan.indexKey key with
 |Some ik=>if negb(kind=?0)then Failure duplicateKey i else
 let endpoint:=ScanCursorNumber.numEnd b value in
 if endpoint=?value then Failure expectedNat value else
 if i<?endpoint then ScanCursorLineControl.loopFuel readers fuel b endpoint false
 (ScanCursorLineControl.kind ik)(ScanCursorWord.readNatAt b value endpoint)pl else Failure noProgress i
 |None=>match readers key with None=>Failure unknownKey i|Some parse=>
 if negb(isAbsent pl)then Failure duplicateKey i else
 match parse b value with Failure tag position=>Failure tag position|Success payload endpoint=>
 if i<?endpoint then ScanCursorLineControl.loopFuel readers fuel b endpoint false kind index payload
 else Failure noProgress i end end end).
Proof.
 unfold quoteView;destruct(negb want);[reflexivity|].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 cbn[finishLineMember];destruct(Scan.indexKey(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[ik|].
 - destruct(negb(kind=?0));[reflexivity|].
   destruct(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))=?
    ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)));[reflexivity|].
   destruct(i<?ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))));reflexivity.
 - destruct(readers(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[parse|];[|reflexivity].
   destruct(negb(isAbsent pl));[reflexivity|].
   destruct(parse b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))))as[payload endpoint|tag position];[|reflexivity].
   destruct(i<?endpoint);reflexivity.
Qed.
Theorem line_prefix readers fuel b i want kind index pl:
 successOnly(ScanCursorLineControl.loopFuel readers fuel b i want kind index pl)=
 throughLineMember readers fuel b i want kind index pl.
Proof.
 revert i want;induction fuel as[|fuel IH];intros i want;[reflexivity|].
 unfold throughLineMember;cbn[viewFuel];unfold viewNext;cbn[ScanCursorLineControl.loopFuel].
 destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH|].
 destruct(ScanCursor.byteAt b i=?125);[reflexivity|].
 destruct(ScanCursor.byteAt b i=?44).
 - destruct want;[reflexivity|apply IH].
 - destruct(ScanCursor.byteAt b i=?34);[symmetry;apply quote_line_finish|reflexivity].
Qed.
End AguaLFrontSourceLinePrefix.
Print Assumptions AguaLFrontSourceLinePrefix.line_prefix.
