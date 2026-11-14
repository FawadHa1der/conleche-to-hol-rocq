(** Display accumulation with byte-backed output Strings and the pinned
    pure input iterator. Every output append is an actual byte append. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanUtf8Encode ScanUtf8Roundtrip ScanDecodedBytes ScanDecodedScalars ScanDecimalRender StringCursorFold StringStorage DisplayStringCursor DisplayAccumulator DisplayEscape.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module DisplayByteStorage.
Record Acc:=mkAcc{out:list nat;len:nat;dropped:nat;full:bool}.
Definition lift a:=mkAcc(StringStorage.Encoded(DisplayAccumulator.out a))
 (DisplayAccumulator.len a)(DisplayAccumulator.dropped a)(DisplayAccumulator.full a).
Definition empty:=mkAcc[]0 0 false.
Definition piece a p raw:=match DisplayStringCursor.length p with
 |None=>None|Some size=>Some(if full a||(DisplayAccumulator.maxLen<?len a+size)then
  mkAcc(out a)(len a)(dropped a+raw)true else
  mkAcc(out a++p)(len a+size)(dropped a)(full a))end.
(** A total erasure of the source proof-carrying String operation. The None
    branch is excluded for every encoded piece used by the display. *)
Definition put a p raw:=match piece a p raw with Some next=>next|None=>a end.
Definition finish a:=if full a then out a++StringStorage.Encoded[8230;91]++
 ScanDecimalRender.reprBytes(dropped a)++StringStorage.Encoded(ScanTypes.bytes(" more characters]"%string))else out a.
Definition chars a input:=StringCursorFold.fold(fun a c=>put a(StringStorage.Encoded[c])1)input a.
Definition escaped a close input:=StringCursorFold.fold(fun a c=>put a(StringStorage.Encoded(DisplayEscape.escapeOne close c))1)input a.
Definition str input:=option_map(fun a=>finish(put a(StringStorage.Encoded[34])0))
 (escaped(put empty(StringStorage.Encoded[34])0)34 input).

Lemma ascii_scalar c:c<128->ScanUtf8Roundtrip.Scalar c.
Proof. unfold ScanUtf8Roundtrip.Scalar;lia. Qed.
Lemma ascii_scalars cs:Forall(fun c=>c<128)cs->Forall ScanUtf8Roundtrip.Scalar cs.
Proof. apply Forall_impl;intros;apply ascii_scalar;assumption. Qed.
Lemma escape_scalars close c:ScanUtf8Roundtrip.Scalar c->
 Forall ScanUtf8Roundtrip.Scalar(DisplayEscape.escapeOne close c).
Proof.
 intro S;unfold DisplayEscape.escapeOne;destruct(c=?92).
 - apply ascii_scalars;repeat(apply Forall_cons;[lia|]);apply Forall_nil.
 - destruct((c=?close)||DisplayEscape.unsafeChar c).
   + apply ascii_scalars;apply DisplayEscape.codeEscape_ascii.
   + constructor;[assumption|constructor].
Qed.
Theorem piece_lift a p raw:Forall ScanUtf8Roundtrip.Scalar p->
 piece(lift a)(StringStorage.Encoded p)raw=Some(lift(DisplayAccumulator.piece a p raw)).
Proof.
 intro P;unfold piece;rewrite StringStorage.length by assumption.
 unfold lift,DisplayAccumulator.piece;cbn[out len dropped full].
 destruct(DisplayAccumulator.full a||(DisplayAccumulator.maxLen<?DisplayAccumulator.len a+List.length p));[reflexivity|].
 cbn[DisplayAccumulator.out DisplayAccumulator.len DisplayAccumulator.dropped DisplayAccumulator.full].
 rewrite StringStorage.append;reflexivity.
Qed.
Theorem put_lift a p raw:Forall ScanUtf8Roundtrip.Scalar p->
 put(lift a)(StringStorage.Encoded p)raw=lift(DisplayAccumulator.piece a p raw).
Proof. intro P;unfold put;rewrite piece_lift by assumption;reflexivity. Qed.
Theorem finish_lift a:finish(lift a)=StringStorage.Encoded(DisplayAccumulator.finish a).
Proof.
 unfold finish,lift,DisplayAccumulator.finish;cbn[out len dropped full].
 destruct(DisplayAccumulator.full a);[|reflexivity].
 rewrite !StringStorage.append;reflexivity.
Qed.
Lemma fold_chars cs a:Forall ScanUtf8Roundtrip.Scalar cs->
 fold_left(fun a c=>put a(StringStorage.Encoded[c])1)cs(lift a)=lift(DisplayAccumulator.chars a cs).
Proof.
 intros S;revert a;induction S as[|c cs Head Tail IH];intro a;[reflexivity|].
 cbn[fold_left];rewrite put_lift by(constructor;[assumption|constructor]).
 apply IH.
Qed.
Lemma fold_escaped cs a close:Forall ScanUtf8Roundtrip.Scalar cs->
 fold_left(fun a c=>put a(StringStorage.Encoded(DisplayEscape.escapeOne close c))1)cs(lift a)=lift(DisplayEscape.escaped a close cs).
Proof.
 intros S;revert a;induction S as[|c cs Head Tail IH];intro a;[reflexivity|].
 cbn[fold_left];rewrite put_lift by(apply escape_scalars;assumption).
 apply IH.
Qed.
Theorem chars_decoded a input cs:Scan.decodeUTF8 input=Some cs->
 chars(lift a)input=Some(lift(DisplayAccumulator.chars a cs)).
Proof.
 intro Dec;unfold chars;rewrite StringCursorFold.decoded with(cs:=cs)by(eauto using ScanDecodedBytes.decoded).
 f_equal;apply fold_chars;eapply ScanDecodedScalars.decoded;exact Dec.
Qed.
Theorem escaped_decoded a close input cs:Scan.decodeUTF8 input=Some cs->
 escaped(lift a)close input=Some(lift(DisplayEscape.escaped a close cs)).
Proof.
 intro Dec;unfold escaped;rewrite StringCursorFold.decoded with(cs:=cs)by(eauto using ScanDecodedBytes.decoded).
 f_equal;apply fold_escaped;eapply ScanDecodedScalars.decoded;exact Dec.
Qed.
Theorem quoted_bytes input cs:Scan.decodeUTF8 input=Some cs->
 str input=Some(StringStorage.Encoded(DisplayEscape.str cs)).
Proof.
 intro Dec;assert(Quote:Forall ScanUtf8Roundtrip.Scalar[34]).
 {constructor;[apply ascii_scalar;lia|constructor]. }
 unfold str;change empty with(lift DisplayAccumulator.empty).
 rewrite put_lift by assumption;rewrite escaped_decoded with(cs:=cs)by assumption.
 cbn[option_map];rewrite put_lift by assumption;rewrite finish_lift;reflexivity.
Qed.
End DisplayByteStorage.
Print Assumptions DisplayByteStorage.piece_lift.
Print Assumptions DisplayByteStorage.quoted_bytes.
