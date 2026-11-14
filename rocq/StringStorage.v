(** The pinned pure String storage invariant: a byte array is the UTF8
    encoding of a list of Unicode scalars. No native extern is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Scan ScanUtf8Encode ScanUtf8Roundtrip DisplayStringCursor.
Import ListNotations.
Unset Implicit Arguments.
Module StringStorage.
Definition Encoded:=ScanUtf8Encode.encodeList.
Definition Valid bytes:=exists cs,Forall ScanUtf8Roundtrip.Scalar cs/\bytes=Encoded cs.
Lemma append left right:Encoded(left++right)=Encoded left++Encoded right.
Proof. apply flat_map_app. Qed.
Lemma bytes cs:Forall(fun c=>c<256)(Encoded cs).
Proof.
 induction cs;[constructor|].
 change(Forall(fun c=>c<256)(ScanUtf8Encode.encode a++Encoded cs)).
 apply Forall_app;split;[apply ScanUtf8Encode.bytes|assumption].
Qed.
Theorem decoded cs:Forall ScanUtf8Roundtrip.Scalar cs->
 DisplayStringCursor.toList(Encoded cs)=Some cs.
Proof. intro S;apply DisplayStringCursor.toList_decoded;[apply bytes|apply ScanUtf8Roundtrip.list_roundtrip;assumption]. Qed.
Theorem length cs:Forall ScanUtf8Roundtrip.Scalar cs->
 DisplayStringCursor.length(Encoded cs)=Some(List.length cs).
Proof. intro S;unfold DisplayStringCursor.length;rewrite decoded by assumption;reflexivity. Qed.
Theorem ofList cs:Forall ScanUtf8Roundtrip.Scalar cs->Valid(Encoded cs).
Proof. intro S;exists cs;auto. Qed.
Theorem empty:Valid[].
Proof. exists[];split;[constructor|reflexivity]. Qed.
Theorem append_valid left right:Valid left->Valid right->Valid(left++right).
Proof.
 intros[xs[X ->]][ys[Y ->]];exists(xs++ys);split;[apply Forall_app;auto|apply eq_sym;apply append].
Qed.
Theorem encoding_injective xs ys:Forall ScanUtf8Roundtrip.Scalar xs->
 Forall ScanUtf8Roundtrip.Scalar ys->Encoded xs=Encoded ys->xs=ys.
Proof.
 intros X Y E;pose proof(decoded xs X)as A;pose proof(decoded ys Y)as B;rewrite E in A;congruence.
Qed.
End StringStorage.
Print Assumptions StringStorage.decoded.
Print Assumptions StringStorage.append_valid.
