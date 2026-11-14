(** The real scanner and reconstructed name table discharge every validity
    premise needed by the pure byte-backed String display operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ScanCursorResult ScanFastLine ScanFastDisplayValidity ScanDecodedBytes DisplayName DisplayEscape DisplayStringCursor ExportNameValidity.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module DisplayParsedStrings.
Theorem component a bytes:Scan.validUTF8 bytes=true->
 DisplayStringCursor.component a bytes=Some(DisplayName.component a(DisplayName.characters bytes)).
Proof.
 intro Valid;destruct(ScanFastDisplayValidity.decode_valid bytes Valid)as[cs[Dec Chars]].
 rewrite Chars;apply DisplayStringCursor.component_decoded;[eapply ScanDecodedBytes.decoded;exact Dec|exact Dec].
Qed.
Theorem quoted bytes:Scan.validUTF8 bytes=true->
 DisplayStringCursor.str bytes=Some(DisplayEscape.str(DisplayName.characters bytes)).
Proof.
 intro Valid;destruct(ScanFastDisplayValidity.decode_valid bytes Valid)as[cs[Dec Chars]].
 rewrite Chars;apply DisplayStringCursor.str_decoded;[eapply ScanDecodedBytes.decoded;exact Dec|exact Dec].
Qed.
Theorem word64_name a b i n pre s next:List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b i=Success(LRName n(NRStr pre s))next->
 DisplayStringCursor.component a s=Some(DisplayName.component a(DisplayName.characters s)).
Proof. intros Size Bytes Run;apply component;exact(ScanFastDisplayValidity.line _ _ _ _ _ Size Bytes Run). Qed.
Theorem word64_safety b i cv value hints safety next:List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b i=Success(LRDecl(DRDef cv value hints safety))next->
 DisplayStringCursor.str safety=Some(DisplayEscape.str(DisplayName.characters safety)).
Proof. intros Size Bytes Run;apply quoted;exact(ScanFastDisplayValidity.line _ _ _ _ _ Size Bytes Run). Qed.
Theorem word64_quotient b i cv kind next:List.length b<Nat.pow 2 64->Forall(fun c=>c<256)b->
 ScanFastLine.scanLine64 b i=Success(LRDecl(DRQuot cv kind))next->
 DisplayStringCursor.str kind=Some(DisplayEscape.str(DisplayName.characters kind)).
Proof. intros Size Bytes Run;apply quoted;exact(ScanFastDisplayValidity.line _ _ _ _ _ Size Bytes Run). Qed.
Theorem reconstructed_name a input st index prefix bytes:
 ExportC.parseBytes input=inr st->table_get(st_names st)index=Some(NStr prefix bytes)->
 DisplayStringCursor.component a bytes=Some(DisplayName.component a(DisplayName.characters bytes)).
Proof.
 intros Parsed Lookup;pose proof(ExportNameValidity.parsed_bytes input st Parsed)as Valid.
 pose proof(ExportNameValidity.lookup_valid(st_names st)index(NStr prefix bytes)Valid Lookup)as Name.
 apply component;exact(proj2 Name).
Qed.
End DisplayParsedStrings.
Print Assumptions DisplayParsedStrings.word64_name.
Print Assumptions DisplayParsedStrings.word64_safety.
Print Assumptions DisplayParsedStrings.word64_quotient.
Print Assumptions DisplayParsedStrings.reconstructed_name.
