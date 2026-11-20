(** The direct hints parser endpoint is bounded by the input on every
    branch, including literals and the final regular-object closing byte. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorLiteral ScanCursorNumber ScanCursorKey ScanCursorValue ScanCursorHints ScanFastKey
 AguaLFrontSourceHintsNumber AguaLFrontSourceHintsObject AguaLFrontSourceHintsLiterals AguaLFrontSourceHints AguaLFrontSourceSubEnd.
Import ListNotations ScanTypes AguaLFrontSourceHintsNumber AguaLFrontSourceHintsObject AguaLFrontSourceHintsLiterals AguaLFrontSourceHints AguaLFrontSourceSubEnd.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHintsBounds.
Lemma strip_prefix_bound prefix input rest:Scan.stripBytes prefix input=Some rest->List.length prefix<=List.length input.
Proof.
 revert input;induction prefix as[|a prefix IH];intros input Run;[cbn;lia|].
 destruct input as[|b input];[discriminate|];cbn[Scan.stripBytes]in Run.
 destruct(Nat.eqb a b);[specialize(IH input Run);cbn;lia|discriminate].
Qed.
Lemma nonempty_literal_bound b i literal:(0<List.length literal)%nat->ScanCursorLiteral.matchLit b i literal 0=true->
 i+List.length literal<=List.length b.
Proof.
 intros Nonempty Match;apply ScanCursorLiteral.matchLit_success in Match;cbn[skipn]in Match.
 pose proof(strip_prefix_bound literal(skipn i b)_ Match)as Bound;rewrite length_skipn in Bound;lia.
Qed.
Lemma hints_choice_bound b i:hintsChoice b i<=List.length b.
Proof.
 unfold hintsChoice;destruct(ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "abbrev""")0)eqn:Abbrev.
 - pose proof(nonempty_literal_bound b(i+1)(ScanTypes.bytes "abbrev""")ltac:(cbn;lia)Abbrev)as Bound;cbn in Bound;lia.
 - destruct(ScanCursorLiteral.matchLit b(i+1)(ScanTypes.bytes "opaque""")0)eqn:Opaque;[|lia].
   pose proof(nonempty_literal_bound b(i+1)(ScanTypes.bytes "opaque""")ltac:(cbn;lia)Opaque)as Bound;cbn in Bound;lia.
Qed.
Lemma hints_number_bound b i:hintsNumber b i<=List.length b.
Proof.
 unfold hintsNumber;destruct(Nat.eqb(ScanCursorNumber.numEnd b i)i);[lia|].
 destruct(Nat.eqb(ScanCursor.byteAt b(ScanCursor.skipWs b(ScanCursorNumber.numEnd b i)))125)eqn:Close;[|lia].
 apply Nat.eqb_eq in Close;pose proof(ScanCursorValue.byte_inside b _ 125 ltac:(lia)Close);lia.
Qed.
Lemma hints_object_bound b i:hintsObject b i<=List.length b.
Proof.
 unfold hintsObject;destruct(Nat.eqb(ScanCursor.byteAt b i)34);[|lia].
 destruct(Nat.eqb(ScanCursorKey.keyEnd b(i+1))0);[lia|].
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try lia.
 destruct(Nat.eqb(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))i);[lia|apply hints_number_bound].
Qed.
Theorem hints_endpoint_bound b i:readerEnd(ScanCursorHints.scanHints b i)<=List.length b.
Proof.
 rewrite <-hints_endpoint_source;unfold hintsEndpoint;destruct(Nat.eqb(ScanCursor.byteAt b i)34);[apply hints_choice_bound|].
 destruct(Nat.eqb(ScanCursor.byteAt b i)123);[apply hints_object_bound|lia].
Qed.
End AguaLFrontSourceHintsBounds.
Print Assumptions AguaLFrontSourceHintsBounds.hints_endpoint_bound.
