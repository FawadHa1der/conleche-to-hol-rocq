(** The source diagnostic interpolation operations, interpreted both as
    characters and as pure byte-backed Strings. Appends remain byte appends. *)
From Stdlib Require Import Lists.List Strings.String Strings.Ascii micromega.Lia.
From ConLeche Require Import Syntax Scan ScanTypes ScanUtf8Roundtrip ScanDecimalRender ScanFastDisplayValidity StringStorage DisplayName DisplayEscape DisplayByteName DisplayByteStorage DisplayScalarValues ExportNameValidity.
Import ListNotations.
Open Scope list_scope.
Unset Implicit Arguments.
Module DisplayMessage.
Inductive Term:=Text(s:string)|Number(n:nat)|Name(n:Syntax.Name)|Quoted(bytes:list nat)|Append(lhs rhs:Term).
Fixpoint characters t:=match t with
 |Text s=>ScanTypes.bytes s|Number n=>ScanDecimalRender.digits n
 |Name n=>DisplayName.render n|Quoted s=>DisplayEscape.str(DisplayName.characters s)
 |Append lhs rhs=>characters lhs++characters rhs end.
Fixpoint bytes t:option(list nat):=match t with
 |Text s=>Some(StringStorage.Encoded(ScanTypes.bytes s))
 |Number n=>Some(ScanDecimalRender.reprBytes n)
 |Name n=>DisplayByteName.render n|Quoted s=>DisplayByteStorage.str s
 |Append lhs rhs=>match bytes lhs,bytes rhs with
   |Some l,Some r=>Some(l++r)|_,_=>None end end.
Fixpoint Valid t:Prop:=match t with
 |Text _|Number _=>True|Name n=>ExportNameValidity.validName n
 |Quoted s=>Scan.validUTF8 s=true|Append lhs rhs=>Valid lhs/\Valid rhs end.
Lemma text_scalars s:Forall ScanUtf8Roundtrip.Scalar(ScanTypes.bytes s).
Proof.
 induction s;[constructor|];constructor;[|assumption].
 apply DisplayByteName.small_scalar;pose proof(nat_ascii_bounded a);lia.
Qed.
Theorem scalars t:Valid t->Forall ScanUtf8Roundtrip.Scalar(characters t).
Proof.
 induction t;cbn[Valid characters];intro V.
 - apply text_scalars.
 - apply DisplayByteName.decimal_scalars.
 - apply DisplayScalarValues.name;assumption.
 - apply DisplayScalarValues.quoted;apply DisplayScalarValues.characters;assumption.
 - apply Forall_app;split;[apply IHt1;exact(proj1 V)|apply IHt2;exact(proj2 V)].
Qed.
Theorem encoded t:Valid t->bytes t=Some(StringStorage.Encoded(characters t)).
Proof.
 induction t;cbn[Valid bytes characters];intro V;try reflexivity.
 - apply DisplayByteName.rendered;assumption.
 - destruct(ScanFastDisplayValidity.decode_valid bytes0 V)as[cs[Dec Chars]].
   rewrite Chars;apply DisplayByteStorage.quoted_bytes;assumption.
 - rewrite IHt1 by exact(proj1 V);rewrite IHt2 by exact(proj2 V).
   rewrite StringStorage.append;reflexivity.
Qed.
Theorem storage t:Valid t->exists b,bytes t=Some b/\StringStorage.Valid b.
Proof.
 intro V;exists(StringStorage.Encoded(characters t));split;[apply encoded;assumption|].
 apply StringStorage.ofList;apply scalars;assumption.
Qed.
End DisplayMessage.
Print Assumptions DisplayMessage.encoded.
Print Assumptions DisplayMessage.storage.
