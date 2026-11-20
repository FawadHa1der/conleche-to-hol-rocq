(** Typed direct-source line field transitions. Source payloads and indices
    remain computed by their parsers; the current machine relation records
    control kinds and endpoints, ready for later payload refinement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecIteration
 AguaLFrontSourceLineState AguaLFrontSourceLineMember AguaLFrontSourceObjectPrefix
 ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorLineControl.
Import ListNotations X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecIteration
 AguaLFrontSourceLineState AguaLFrontSourceLineMember AguaLFrontSourceObjectPrefix ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module AguaLFrontSourceLineField.
Inductive LineSourceStep:=LineSourceDone|LineSourceMore:nat->nat->nat->LinePayload->LineSourceStep.
Definition lineSourceField(readers:Key->option(Bytes->nat->Result LinePayload))b position key start kind index pl:=
 match Scan.indexKey key with
 |Some ik=>if negb(Nat.eqb kind 0)then LineSourceDone else
 let endpoint:=ScanCursorNumber.numEnd b start in
 if Nat.eqb endpoint start then LineSourceDone else
 if Nat.ltb position endpoint then LineSourceMore endpoint(ScanCursorLineControl.kind ik)(ScanCursorWord.readNatAt b start endpoint)pl
 else LineSourceDone
 |None=>match readers key with
 |None=>LineSourceDone
 |Some parse=>if negb(isAbsent pl)then LineSourceDone else
 match parse b start with
 |Failure _ _=>LineSourceDone
 |Success payload endpoint=>if Nat.ltb position endpoint then LineSourceMore endpoint kind index payload else LineSourceDone end end end.
Record LineFieldState m endpoint kind payload s:Prop:={
 field_heap:heap s=m;field_endpoint:locals s 13%nat=W(Z.of_nat endpoint);
 field_kind:locals s 2%nat=W(Z.of_nat kind);
 field_payload:locals s 3%nat=W(Z.of_nat(linePayloadKind payload))}.
Definition LineFieldPost m source q s:=match source with
 |LineSourceDone=>q=Returned lineRecError
 |LineSourceMore endpoint kind _ payload=>q=Normal/\LineFieldState m endpoint kind payload s end.
Definition LineContinuePost m source q s:=match source with
 |LineSourceDone=>q=Returned lineRecError
 |LineSourceMore endpoint kind _ payload=>q=Normal/\LineSourceState m endpoint false kind payload s end.
Lemma line_field_next m endpoint kind pl s:LineFieldState m endpoint kind pl s->
 LineSourceState m endpoint false kind pl(lineRecNext s).
Proof. intros[Heap End Kind Payload];constructor;cbn[lineRecNext setLoc heap locals Nat.eqb];assumption||reflexivity. Qed.
Lemma line_field_equation readers b kind index pl position key start:
 finishLineComplete readers b kind index pl(AguaLFrontSourceMemberView.AguaLFrontSourceMemberView.MemberField position key start)=
 match lineSourceField readers b position key start kind index pl with
 |LineSourceDone=>None
 |LineSourceMore endpoint nextKind nextIndex payload=>
 successOnly(ScanCursorLineControl.scanLoop readers b endpoint false nextKind nextIndex payload)end.
Proof.
 unfold lineSourceField;cbn[finishLineComplete];destruct(Scan.indexKey key)as[ik|].
 - destruct(negb(Nat.eqb kind 0)),(Nat.eqb(ScanCursorNumber.numEnd b start)start),
   (Nat.ltb position(ScanCursorNumber.numEnd b start));reflexivity.
 - destruct(readers key)as[parse|];[|reflexivity].
   destruct(negb(isAbsent pl));[reflexivity|].
   destruct(parse b start)as[payload endpoint|tag error];[destruct(Nat.ltb position endpoint)|];reflexivity.
Qed.
End AguaLFrontSourceLineField.
Print Assumptions AguaLFrontSourceLineField.line_field_equation.
