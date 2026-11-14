(** Complete actual validating-unescape execution has an explicit linear
    fuel bound and returns the exact source decoding/UTF-8 decision. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidInvocation
 AguaLFrontUnescapeCode AguaLFrontSourceUnescape AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescapeBodyComplete.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidInvocation
 AguaLFrontUnescapeCode AguaLFrontSourceUnescape AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescapeBodyComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeInvocation.
Local Opaque word byte U W.
Theorem unescape_exists p fuel classes name validName charName byteName valueName hexName threeName nextName s index ending:
 lookup p name=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->U ending+4<wordModulus ->
 (List.length(bytes(heap s)243)+Z.to_nat(U ending-U index)+4<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[index;ending]s=Ok(values,final).
Proof.
 intros Name Valid Char Bytes Hex Four Three Next Bound Room Enough;destruct fuel as[|fuel];[lia|].
 destruct(unescape_body_exists p fuel classes validName charName byteName valueName hexName threeName nextName
  (State(heap s)(localsInit[index;ending]))Valid Char Bytes Hex Four Three Next Bound Room Enough)as[q[t Body]].
 unfold invoke;rewrite Name.
 change(exists values final,bind(step p(exec p fuel)(unescapeBody validName byteName hexName nextName)
  (State(heap s)(localsInit[index;ending])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 rewrite Body;cbn[bind];eauto.
Qed.
Theorem unescape_source_complete p fuel name validName charName byteName valueName hexName threeName nextName s index ending:
 lookup p name=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid asciiClasses charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U index<=U ending ->U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->U ending+4<wordModulus ->
 (List.length(bytes(heap s)243)+Z.to_nat(U ending-U index)+4<fuel)%nat ->
 invoke p(exec p fuel)name[index;ending]s=Ok([if sourceUnescape(heap s)ending index then W 1 else W 0],s).
Proof.
 intros Name Valid Char Bytes Hex Four Three Next Order Bound Size Room Enough.
 destruct(unescape_exists p fuel asciiClasses name validName charName byteName valueName hexName threeName nextName
  s index ending Name Valid Char Bytes Hex Four Three Next Bound Room Enough)as[values[final Run]].
 destruct(unescape_source_invoke p fuel name validName charName byteName valueName hexName threeName nextName s index ending
  values final Name Valid Char Bytes Hex Four Three Next Order Bound Size Room Run)as[Values Final];subst;exact Run.
Qed.
Theorem unescape_source_finite p name validName charName byteName valueName hexName threeName nextName s index ending:
 lookup p name=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid asciiClasses charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U index<=U ending ->U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->U ending+4<wordModulus ->
 invoke p(exec p(5+2*List.length(bytes(heap s)243)))name[index;ending]s=
 Ok([if sourceUnescape(heap s)ending index then W 1 else W 0],s).
Proof.
 intros Name Valid Char Bytes Hex Four Three Next Order Bound Size Room.
 apply(unescape_source_complete p _ name validName charName byteName valueName hexName threeName nextName);
 try assumption;pose proof(utf8_valid_budget(heap s)index ending Bound);lia.
Qed.
End AguaLFrontSourceUnescapeInvocation.
Print Assumptions AguaLFrontSourceUnescapeInvocation.unescape_source_finite.
