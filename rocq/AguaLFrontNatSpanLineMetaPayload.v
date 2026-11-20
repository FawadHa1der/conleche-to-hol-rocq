(** The actual metadata arm stores the source header tag and preserves the numeric index word. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecMeta AguaLFrontLineRecDispatch AguaLFrontBracedInvocation
 AguaLFrontSourceBraced AguaLFrontSourceByteGuard AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontNatSpanLinePayload AguaLFrontSourceNatListWords ScanTypes Scan ScanCursor ScanCursorResult ScanCursorPayload ScanCursorHeader ScanCursorBraced.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontLineRecCode AguaLFrontLineRecMeta AguaLFrontLineRecDispatch AguaLFrontBracedInvocation
 AguaLFrontSourceBraced AguaLFrontSourceByteGuard AguaLFrontSourceMemberModel AguaLFrontSourceMemberView
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineDispatch AguaLFrontSourceLineScalar
 AguaLFrontNatSpanLinePayload AguaLFrontSourceNatListWords ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineMetaPayload.
Local Opaque word byte U W eqb bracedValue.
Theorem natspan_line_meta_payload readers m s i want kind index pl position start q t:
 lineMetaReader readers=bracedValue->
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 (position<start<=List.length(frontInput m))%nat->
 lineKeyModel readers kMeta(lineSourceMember s(MemberField position kMeta start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position kMeta start kind index pl)t.
Proof.
 intros Meta[IndexPayload PayloadValue][Heap Cursor Want Kind Payload]Size Bounds.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 cbn[lineKeyModel lineSourceField Scan.indexKey ScanCursorPayload.readers];unfold lineRecMetaModel;
 cbn[lineSourceMember viewWords encodeMember setLocs setLoc heap locals hd tl map Nat.eqb];
 rewrite Heap,Payload,line_payload_zero.
 destruct(negb(isAbsent pl));[intro Run;inversion Run;exact I|].
 change(W 123)with(W(Z.of_nat 123));rewrite byte_guard_source by(unfold wordModulus in *;lia).
 rewrite word_constant_value by lia;rewrite Nat2Z.id;unfold ScanCursorHeader.scanHeader.
 destruct(negb(Nat.eqb(ScanCursor.byteAt(frontInput m)start)123))eqn:Opening;
 [intro Run;inversion Run;exact I|].
 apply negb_false_iff,Nat.eqb_eq in Opening.
 assert(Inside:(start<List.length(frontInput m))%nat).
 { destruct(lt_dec start(List.length(frontInput m)));[assumption|].
   unfold ScanCursor.byteAt in Opening;rewrite nth_overflow in Opening by lia;discriminate. }
 rewrite Meta,braced_value_source_zero by exact Size;rewrite natural_increment.
 rewrite word_constant_value by lia;rewrite Nat2Z.id;replace(Datatypes.S start)with(start+1)%nat by lia.
 cbn[setLocs setLoc locals hd tl Nat.eqb].
 set(ending:=ScanCursorBraced.skipBraced(frontInput m)(start+1)0).
 assert(EndBound:(ending<=List.length(frontInput m))%nat).
 { destruct(Nat.eq_dec ending 0);[lia|pose proof(ScanCursorBraced.bounds(frontInput m)(start+1)0 n);fold ending in H;lia]. }
 change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 destruct(Nat.eqb ending 0)eqn:Zero;[intro Run;inversion Run;exact I|].
 apply Nat.eqb_neq in Zero;pose proof(ScanCursorBraced.bounds(frontInput m)(start+1)0 Zero)as End;fold ending in End.
 rewrite !word_constant_value by lia.
 assert(Progress:(Z.of_nat ending<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia);rewrite Progress.
 assert(SourceProgress:Nat.ltb position ending=true)by(apply Nat.ltb_lt;lia);rewrite SourceProgress.
 intro Run;injection Run as Flow State;subst q t;unfold NatSpanPayloadPost,NatSpanPayloadState;
 cbn[setLoc heap locals Nat.eqb];split;[exact IndexPayload|reflexivity].
Qed.
End AguaLFrontNatSpanLineMetaPayload.
Print Assumptions AguaLFrontNatSpanLineMetaPayload.natspan_line_meta_payload.
