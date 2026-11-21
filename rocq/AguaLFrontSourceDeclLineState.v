(** A successful source declaration line cannot acquire an index or replace
    an existing payload. These facts come from the complete source loop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 ScanCursorNumber ScanCursorWord ScanCursorResult ScanCursorLineControl
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceLineMember AguaLFrontSourceLineClose.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceLineMember AguaLFrontSourceLineClose.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclLineState.
Theorem declaration_line_state readers fuel b i want kind index payload record ending:
 ScanCursorLineControl.loopFuel readers fuel b i want kind index payload=Success(LRDecl record)ending->
 kind=0/\(payload=LPAbsent\/payload=LPDecl record).
Proof.
 revert i want kind index payload record ending;induction fuel as[|fuel IH];
 intros i want kind index payload record ending Run;[discriminate|].
 cbn[ScanCursorLineControl.loopFuel]in Run.
 destruct(i<?List.length b);[|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[eapply IH;exact Run|].
 destruct(ScanCursor.byteAt b i=?125).
 - destruct(want&&(negb(kind=?0)||negb(isAbsent payload)));[discriminate|].
   destruct payload;destruct kind as[|[|[|[|extra]]]];try discriminate.
   injection Run as Record Ending;subst;auto.
 - destruct(ScanCursor.byteAt b i=?44).
   + destruct want;[discriminate|eapply IH;exact Run].
   + destruct(ScanCursor.byteAt b i=?34);[|discriminate];destruct(negb want);[discriminate|].
     destruct(ScanCursorKey.keyEnd b(i+1)=?0);[discriminate|].
     destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[discriminate|].
     destruct(Scan.indexKey(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[ik|].
     * destruct(negb(kind=?0));[discriminate|].
       destruct(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))=?
        ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)));[discriminate|].
       destruct(i<?ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))));[|discriminate].
       destruct(IH _ _ _ _ _ _ _ Run)as[Impossible _];destruct ik;discriminate.
     * destruct(readers(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[parse|];[|discriminate].
       destruct(negb(isAbsent payload))eqn:Absent;[discriminate|].
       destruct(parse b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))))as[pl e|tag position];[|discriminate].
       destruct(i<?e);[|discriminate].
       destruct(IH _ _ _ _ _ _ _ Run)as[Kind _];split;[exact Kind|].
       destruct payload;cbn[isAbsent negb]in Absent;try discriminate;auto.
Qed.
Theorem declaration_scan_state readers b i want kind index payload record ending:
 successOnly(ScanCursorLineControl.scanLoop readers b i want kind index payload)=Some(LRDecl record,ending)->
 kind=0/\(payload=LPAbsent\/payload=LPDecl record).
Proof.
 intro Source;unfold ScanCursorLineControl.scanLoop in Source.
 destruct(ScanCursorLineControl.loopFuel readers(length b-i)b i want kind index payload)as[value endpoint|tag error]eqn:Read;
 [|discriminate];injection Source as Value End;subst;eapply declaration_line_state;exact Read.
Qed.
Theorem declaration_line_finished readers b i want index previous record ending:
 successOnly(ScanCursorLineControl.scanLoop readers b i want 0 index(LPDecl previous))=Some(LRDecl record,ending)->
 previous=record/\exists closing,memberView b i want=MemberClose closing false/\ending=S closing.
Proof.
 intro Source;destruct(declaration_scan_state _ _ _ _ _ _ _ _ _ Source)as[_[Impossible|Same]];
 [discriminate|injection Same as Same;subst previous].
 split;[reflexivity|];rewrite line_member in Source.
 destruct(memberView b i want)as[|position trailing|position key value]eqn:View;
 cbn[finishLineComplete]in Source;[discriminate| |].
 - cbn[lineCloseSource isAbsent Nat.eqb negb orb andb]in Source.
   destruct trailing;[discriminate|];injection Source as End;exists position;auto.
 - destruct(Scan.indexKey key)as[ik|].
   + cbn[negb Nat.eqb]in Source.
     destruct(ScanCursorNumber.numEnd b value=?value);[discriminate|].
     destruct(position<?ScanCursorNumber.numEnd b value);[|discriminate].
     destruct(declaration_scan_state _ _ _ _ _ _ _ _ _ Source)as[Impossible _];destruct ik;discriminate.
   + destruct(readers key);discriminate.
Qed.
End AguaLFrontSourceDeclLineState.
Print Assumptions AguaLFrontSourceDeclLineState.declaration_line_finished.
