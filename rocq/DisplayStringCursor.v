(** Display's input String operations backed by the pinned pure UTF8
    decoder and position iterator, with the original character accumulator. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Scan ScanUtf8Library StringCursorFold DisplayAccumulator DisplayEscape DisplayIdentifier DisplayName.
Import ListNotations DisplayAccumulator.
Unset Implicit Arguments.
Module DisplayStringCursor.
Definition toList:=ScanUtf8Library.decode.
Definition length b:=option_map(@List.length nat)(toList b).
Definition chars a b:=StringCursorFold.fold(fun a c=>piece a[c]1)b a.
Definition escaped a close b:=StringCursorFold.fold(fun a c=>piece a(DisplayEscape.escapeOne close c)1)b a.
Definition idShaped b:=option_map DisplayIdentifier.idShaped(toList b).
Definition component a b:=match idShaped b with
  |None=>None|Some true=>chars a b
  |Some false=>option_map(fun a=>piece a[187]0)(escaped(piece a[171]0)187 b)end.
Definition str b:=option_map(fun a=>finish(piece a[34]0))(escaped(piece empty[34]0)34 b).
Theorem toList_decoded b cs:Forall(fun c=>c<256)b->Scan.decodeUTF8 b=Some cs->toList b=Some cs.
Proof. intros B D;unfold toList;rewrite ScanUtf8Library.decode_source by assumption;assumption. Qed.
Theorem length_decoded b cs:Forall(fun c=>c<256)b->Scan.decodeUTF8 b=Some cs->length b=Some(List.length cs).
Proof. intros B D;unfold length;rewrite(toList_decoded b cs B D);reflexivity. Qed.
Theorem chars_decoded a b cs:Forall(fun c=>c<256)b->Scan.decodeUTF8 b=Some cs->chars a b=Some(DisplayAccumulator.chars a cs).
Proof. apply StringCursorFold.decoded. Qed.
Theorem escaped_decoded a close b cs:Forall(fun c=>c<256)b->Scan.decodeUTF8 b=Some cs->escaped a close b=Some(DisplayEscape.escaped a close cs).
Proof. apply StringCursorFold.decoded. Qed.
Theorem component_decoded a b cs:Forall(fun c=>c<256)b->Scan.decodeUTF8 b=Some cs->component a b=Some(DisplayName.component a cs).
Proof.
 intros B D;unfold component,idShaped;rewrite(toList_decoded b cs B D);cbn[option_map].
 unfold DisplayName.component;destruct(DisplayIdentifier.idShaped cs).
 - apply chars_decoded;assumption.
 - rewrite(escaped_decoded _ _ b cs B D);reflexivity.
Qed.
Theorem str_decoded b cs:Forall(fun c=>c<256)b->Scan.decodeUTF8 b=Some cs->str b=Some(DisplayEscape.str cs).
Proof. intros B D;unfold str;rewrite(escaped_decoded _ _ b cs B D);reflexivity. Qed.
End DisplayStringCursor.
Print Assumptions DisplayStringCursor.component_decoded.
Print Assumptions DisplayStringCursor.str_decoded.
