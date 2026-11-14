(** All displayed strings in an actual complete Fast record are valid UTF8. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanFastLine ScanAllStringValidity DisplayName.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanFastDisplayValidity.
Theorem line width b i value next:List.length b<width->Forall(fun c=>c<256)b->
 ScanFastLine.scanLineFwd width b i=Success value next->ScanAllStringValidity.record value.
Proof.
 intros Size Bytes Run;pose proof(ScanFastLine.refines width b i Size Bytes)as Reading.
 pose proof(ScanAllStringValidity.line(skipn i b))as Valid.
 rewrite <-Reading,Run in Valid;destruct next;exact Valid.
Qed.
Theorem record width b value next:List.length b<width->Forall(fun c=>c<256)b->
 ScanFastLine.scanRecord width b=Success value next->ScanAllStringValidity.record value.
Proof.
 intros Size Bytes Run;pose proof(ScanFastLine.record_refines width b Size Bytes)as Reading.
 pose proof(ScanAllStringValidity.scanRecord b)as Valid.
 rewrite <-Reading,Run in Valid;exact Valid.
Qed.
Lemma decode_valid s:Scan.validUTF8 s=true->exists chars,
 Scan.decodeUTF8 s=Some chars /\ DisplayName.characters s=chars.
Proof.
 unfold Scan.validUTF8;destruct(Scan.decodeUTF8 s)as[chars|]eqn:E;[|discriminate].
 intros _;exists chars;split;[reflexivity|apply DisplayName.characters_representation;assumption].
Qed.
Theorem word64_name b i n pre s next:List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b i=Success(LRName n(NRStr pre s))next->
 exists chars,Scan.decodeUTF8 s=Some chars /\ DisplayName.characters s=chars.
Proof.
 intros Size Bytes Run;apply decode_valid;exact(line _ _ _ _ _ Size Bytes Run).
Qed.
Theorem word64_safety b i cv value hints safety next:List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b i=Success(LRDecl(DRDef cv value hints safety))next->
 exists chars,Scan.decodeUTF8 safety=Some chars /\ DisplayName.characters safety=chars.
Proof.
 intros Size Bytes Run;apply decode_valid;exact(line _ _ _ _ _ Size Bytes Run).
Qed.
Theorem word64_quotient b i cv kind next:List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b i=Success(LRDecl(DRQuot cv kind))next->
 exists chars,Scan.decodeUTF8 kind=Some chars /\ DisplayName.characters kind=chars.
Proof.
 intros Size Bytes Run;apply decode_valid;exact(line _ _ _ _ _ Size Bytes Run).
Qed.
End ScanFastDisplayValidity.
Print Assumptions ScanFastDisplayValidity.word64_name.
Print Assumptions ScanFastDisplayValidity.word64_safety.
Print Assumptions ScanFastDisplayValidity.word64_quotient.
