(** The exact UTF8 split/append laws used by upstream ConAgua StrLink.
    A scalar encoding separates raw byte runs even when either run is bad. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Scan ScanUtf8Encode ScanUtf8Roundtrip ScanUtf8Boundary.
Import ListNotations.
Unset Implicit Arguments.
Module ScanUtf8Segments.
Theorem scalar_tail cp tail:ScanUtf8Roundtrip.Scalar cp->
 Scan.validUTF8(Scan.utf8Of cp++tail)=Scan.validUTF8 tail.
Proof.
 intro S;unfold Scan.validUTF8;rewrite ScanUtf8Roundtrip.scalar_append by assumption.
 destruct(Scan.decodeUTF8 tail);reflexivity.
Qed.
Theorem valid_split left right cp:ScanUtf8Roundtrip.Scalar cp->
 Scan.validUTF8(left++Scan.utf8Of cp++right)=Scan.validUTF8 left&&Scan.validUTF8 right.
Proof.
 intro S;rewrite ScanUtf8Boundary.valid_append by apply ScanUtf8Boundary.encoded_start.
 rewrite scalar_tail by assumption;reflexivity.
Qed.
Definition EndsChar bytes:=bytes=[] \/ exists prefix cp,
 bytes=prefix++Scan.utf8Of cp /\ ScanUtf8Roundtrip.Scalar cp.
Theorem valid_append left right:EndsChar left->
 Scan.validUTF8(left++right)=Scan.validUTF8 left&&Scan.validUTF8 right.
Proof.
 intros[Empty|[pre[cp[Value Scalar]]]];[subst;reflexivity|subst left].
 rewrite <-app_assoc,valid_split by assumption.
 pose proof(valid_split pre[]cp Scalar)as V;rewrite app_nil_r in V.
 cbn[Scan.validUTF8 Scan.decodeUTF8]in V;rewrite andb_true_r in V;rewrite V;reflexivity.
Qed.
Theorem library_valid_split left right cp:ScanUtf8Roundtrip.Scalar cp->
 Scan.validUTF8(left++ScanUtf8Encode.encode cp++right)=Scan.validUTF8 left&&Scan.validUTF8 right.
Proof.
 intro S;rewrite ScanUtf8Encode.encode_source by exact(proj1 S);apply valid_split;assumption.
Qed.
End ScanUtf8Segments.
Print Assumptions ScanUtf8Segments.valid_split.
Print Assumptions ScanUtf8Segments.valid_append.
