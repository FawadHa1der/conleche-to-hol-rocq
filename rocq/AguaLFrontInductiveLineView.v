(** Complete successful source inductive declaration lines have precisely
    one real declaration member followed by the accepted closing brace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Scan ScanTypes ScanCursorResult ScanCursorPayload ScanCursorIndDecl ScanCursorLineControl ScanFastLineLoop
 ScanCursorNumber ScanCursorWord AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceLineMember AguaLFrontSourceLineClose
 AguaLFrontSourceDeclLineState AguaLFrontInductiveLineReader AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceLineMember AguaLFrontSourceLineClose
 AguaLFrontSourceDeclLineState AguaLFrontInductiveLineReader AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveLineView.
Definition InductiveLineView b i types ctors recs ending:=exists position index endpoint closing,
 memberView b i true=MemberField position kInductive index/\
 ScanCursorIndDecl.scanIndDecl b index=Success(DRInd types ctors recs)endpoint/\position<endpoint/\
 memberView b endpoint false=MemberClose closing false/\ending=S closing.
Theorem inductive_line_view b i types ctors recs ending:
 ScanFastLineLoop.scanLineLoop b i true 0 0 LPAbsent=Success(LRDecl(DRInd types ctors recs))ending->
 InductiveLineView b i types ctors recs ending.
Proof.
 intro Read;unfold ScanFastLineLoop.scanLineLoop in Read;rewrite ScanFastLineLoop.loop_spec in Read.
 change(ScanCursorLineControl.scanLoop ScanCursorPayload.readers b i true 0 0 LPAbsent=Success(LRDecl(DRInd types ctors recs))ending)in Read.
 assert(Source:successOnly(ScanCursorLineControl.scanLoop ScanCursorPayload.readers b i true 0 0 LPAbsent)=Some(LRDecl(DRInd types ctors recs),ending))
 by(rewrite Read;reflexivity).
 rewrite line_member in Source.
 destruct(memberView b i true)as[|position trailing|position key index]eqn:View;
 cbn[finishLineComplete]in Source;[discriminate| |].
 - destruct trailing;discriminate.
 - destruct(Scan.indexKey key)as[ik|].
   + cbn[negb Nat.eqb]in Source.
     destruct(ScanCursorNumber.numEnd b index=?index);[discriminate|].
     destruct(position<?ScanCursorNumber.numEnd b index);[|discriminate].
     destruct(declaration_scan_state _ _ _ _ _ _ _ _ _ Source)as[Impossible _];destruct ik;discriminate.
   + destruct(ScanCursorPayload.readers key)as[parse|]eqn:Selected;[|discriminate].
     cbn[isAbsent negb]in Source.
     destruct(parse b index)as[payload endpoint|tag bad]eqn:Parsed;[|discriminate].
     destruct(position<?endpoint)eqn:Progress;[|discriminate];apply Nat.ltb_lt in Progress.
     destruct(declaration_scan_state _ _ _ _ _ _ _ _ _ Source)as[_ Shape].
     destruct(inductive_line_reader key parse b index payload types ctors recs endpoint Selected Parsed Shape)as[Key[Payload Reader]].
     subst key payload.
     destruct(declaration_line_finished _ _ _ _ _ _ _ _ Source)as[_[closing[Close Ending]]].
     exists position,index,endpoint,closing;repeat split;assumption.
Qed.
End AguaLFrontInductiveLineView.
Print Assumptions AguaLFrontInductiveLineView.inductive_line_view.
