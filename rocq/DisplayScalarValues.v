(** Every emitted display character remains a Unicode scalar. Consequently
    the byte-backed renderers satisfy the pinned String storage invariant. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Scan ScanTypes ScanUtf8Roundtrip ScanDecodedScalars ScanFastDisplayValidity ScanDecimalRender DisplayAccumulator DisplayEscape DisplayIdentifier DisplayName DisplayByteStorage DisplayByteName StringStorage ExportNameValidity.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module DisplayScalarValues.
Definition Valid a:=Forall ScanUtf8Roundtrip.Scalar(DisplayAccumulator.out a).
Lemma small_list cs:Forall(fun c=>c<2048)cs->Forall ScanUtf8Roundtrip.Scalar cs.
Proof. apply Forall_impl;intros;apply DisplayByteName.small_scalar;assumption. Qed.
Lemma empty:Valid DisplayAccumulator.empty.
Proof. constructor. Qed.
Lemma piece a p raw:Valid a->Forall ScanUtf8Roundtrip.Scalar p->Valid(DisplayAccumulator.piece a p raw).
Proof.
 intros A P;unfold DisplayAccumulator.piece;destruct(DisplayAccumulator.full a||
 (DisplayAccumulator.maxLen<?DisplayAccumulator.len a+List.length p));[exact A|].
 unfold Valid;cbn[DisplayAccumulator.out];apply Forall_app;auto.
Qed.
Lemma chars cs a:Valid a->Forall ScanUtf8Roundtrip.Scalar cs->Valid(DisplayAccumulator.chars a cs).
Proof.
 intros A S;revert a A;induction S as[|c cs Head Tail IH];intros a A;[exact A|].
 change(Valid(DisplayAccumulator.chars(DisplayAccumulator.piece a[c]1)cs)).
 apply IH;apply piece;[assumption|constructor;[assumption|constructor]].
Qed.
Lemma escaped cs a close:Valid a->Forall ScanUtf8Roundtrip.Scalar cs->Valid(DisplayEscape.escaped a close cs).
Proof.
 intros A S;revert a A;induction S as[|c cs Head Tail IH];intros a A;[exact A|].
 change(Valid(DisplayEscape.escaped(DisplayAccumulator.piece a(DisplayEscape.escapeOne close c)1)close cs)).
 apply IH;apply piece;[assumption|apply DisplayByteStorage.escape_scalars;assumption].
Qed.
Lemma finish a:Valid a->Forall ScanUtf8Roundtrip.Scalar(DisplayAccumulator.finish a).
Proof.
 intro A;unfold DisplayAccumulator.finish;destruct(DisplayAccumulator.full a);[|exact A].
 rewrite !Forall_app;split;[exact A|split].
 - constructor.
   + unfold ScanUtf8Roundtrip.Scalar;change((8230<1114112 /\ (8230<55296 \/57343<8230))%Z);lia.
   + constructor;[apply DisplayByteName.small_scalar;lia|constructor].
 - split;[apply DisplayByteName.decimal_scalars|].
   apply DisplayByteStorage.ascii_scalars;vm_compute;repeat(apply Forall_cons;[lia|]);apply Forall_nil.
Qed.
Theorem quoted cs:Forall ScanUtf8Roundtrip.Scalar cs->Forall ScanUtf8Roundtrip.Scalar(DisplayEscape.str cs).
Proof.
 intro S;unfold DisplayEscape.str;apply finish;apply piece.
 - apply escaped;[apply piece;[apply empty|]|assumption].
   apply small_list;constructor;[lia|constructor].
 - apply small_list;constructor;[lia|constructor].
Qed.
Lemma component a cs:Valid a->Forall ScanUtf8Roundtrip.Scalar cs->Valid(DisplayName.component a cs).
Proof.
 intros A C;unfold DisplayName.component;destruct(DisplayIdentifier.idShaped cs).
 - apply chars;assumption.
 - apply piece.
   + apply escaped;[apply piece;[assumption|]|assumption].
     apply small_list;constructor;[lia|constructor].
   + apply small_list;constructor;[lia|constructor].
Qed.
Lemma characters s:Scan.validUTF8 s=true->Forall ScanUtf8Roundtrip.Scalar(DisplayName.characters s).
Proof.
 intro Valid;destruct(ScanFastDisplayValidity.decode_valid s Valid)as[cs[Dec Chars]].
 rewrite Chars;eapply ScanDecodedScalars.decoded;exact Dec.
Qed.
Lemma step a c:Valid(fst a)->DisplayByteName.Good c->Valid(fst(DisplayName.step a c)).
Proof.
 destruct a as[a first];intros A C;unfold DisplayName.step;destruct first;destruct c;cbn[fst].
 - apply component;[exact A|apply characters;exact C].
 - apply chars;[exact A|apply DisplayByteName.decimal_scalars].
 - apply component;[apply piece;[exact A|]|apply characters;exact C].
   apply small_list;constructor;[lia|constructor].
 - apply chars;[apply piece;[exact A|]|apply DisplayByteName.decimal_scalars].
   apply small_list;constructor;[lia|constructor].
Qed.
Lemma fold cs a:Forall DisplayByteName.Good cs->Valid(fst a)->Valid(fst(fold_left DisplayName.step cs a)).
Proof.
 intros C;revert a;induction C as[|c cs Head Tail IH];intros a A;[exact A|].
 cbn[fold_left];apply IH;apply step;assumption.
Qed.
Theorem name n:ExportNameValidity.validName n->Forall ScanUtf8Roundtrip.Scalar(DisplayName.render n).
Proof.
 intro N;destruct n as[|p s|p k].
 - apply DisplayByteStorage.ascii_scalars;vm_compute;repeat(apply Forall_cons;[lia|]);apply Forall_nil.
 - apply finish;unfold DisplayName.body;apply fold;[apply DisplayByteName.components;[exact N|constructor]|apply empty].
 - apply finish;unfold DisplayName.body;apply fold;[apply DisplayByteName.components;[exact N|constructor]|apply empty].
Qed.
Theorem quoted_storage input cs:Scan.decodeUTF8 input=Some cs->exists bytes,
 DisplayByteStorage.str input=Some bytes/\StringStorage.Valid bytes.
Proof.
 intro D;exists(StringStorage.Encoded(DisplayEscape.str cs));split.
 - apply DisplayByteStorage.quoted_bytes;assumption.
 - apply StringStorage.ofList;apply quoted;eapply ScanDecodedScalars.decoded;exact D.
Qed.
Theorem name_storage n:ExportNameValidity.validName n->exists bytes,
 DisplayByteName.render n=Some bytes/\StringStorage.Valid bytes.
Proof.
 intro V;exists(StringStorage.Encoded(DisplayName.render n));split.
 - apply DisplayByteName.rendered;assumption.
 - apply StringStorage.ofList;apply name;assumption.
Qed.
End DisplayScalarValues.
Print Assumptions DisplayScalarValues.quoted_storage.
Print Assumptions DisplayScalarValues.name_storage.
