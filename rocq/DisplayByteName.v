(** Full name display using pure byte-backed String accumulation and input
    iteration, including numeric components and source elision markers. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ScanTypes Scan ScanDecimalRender ScanUtf8Roundtrip ScanDecodedBytes StringStorage DisplayAccumulator DisplayIdentifier DisplayName DisplayStringCursor DisplayByteStorage ExportNameValidity ScanFastDisplayValidity.
Import ListNotations.
Open Scope list_scope.
Unset Implicit Arguments.
Module DisplayByteName.
Definition component a bytes:=match DisplayStringCursor.idShaped bytes with
 |None=>None|Some true=>DisplayByteStorage.chars a bytes
 |Some false=>option_map(fun a=>DisplayByteStorage.put a(StringStorage.Encoded[187])0)
   (DisplayByteStorage.escaped(DisplayByteStorage.put a(StringStorage.Encoded[171])0)187 bytes)end.
Definition liftPair(a:DisplayAccumulator.Acc*bool):=(DisplayByteStorage.lift(fst a),snd a).
Definition Good(c:ScanTypes.Bytes+nat):Prop:=match c with inl bytes=>Scan.validUTF8 bytes=true|inr _=>True end.
Definition step(a:DisplayByteStorage.Acc*bool)(c:ScanTypes.Bytes+nat):option(DisplayByteStorage.Acc*bool):=
 let '(a,first):=a in let a:=if first then a else DisplayByteStorage.put a(StringStorage.Encoded[46])1 in
 option_map(fun a=>(a,false))(match c with
 |inl bytes=>component a bytes|inr n=>DisplayByteStorage.chars a(ScanDecimalRender.reprBytes n)end).
Fixpoint fold cs a:=match cs with[]=>Some a|c::cs=>match step a c with
 |None=>None|Some a=>fold cs a end end.
Definition render n:=match n with
 |NAnon=>Some(StringStorage.Encoded(ScanTypes.bytes("[anonymous]"%string)))
 |_=>option_map(fun a=>DisplayByteStorage.finish(fst a))
   (fold(DisplayName.componentList n[])(DisplayByteStorage.empty,true))end.
Lemma small_scalar c:c<2048->ScanUtf8Roundtrip.Scalar c.
Proof. unfold ScanUtf8Roundtrip.Scalar;lia. Qed.
Theorem component_lift a bytes:Scan.validUTF8 bytes=true->
 component(DisplayByteStorage.lift a)bytes=Some(DisplayByteStorage.lift(DisplayName.component a(DisplayName.characters bytes))).
Proof.
 intro Valid;destruct(ScanFastDisplayValidity.decode_valid bytes Valid)as[cs[Dec Chars]].
 unfold component,DisplayStringCursor.idShaped.
 rewrite DisplayStringCursor.toList_decoded with(cs:=cs)by(eauto using ScanDecodedBytes.decoded).
 rewrite Chars;cbn[option_map];unfold DisplayName.component;destruct(DisplayIdentifier.idShaped cs).
 - apply DisplayByteStorage.chars_decoded;assumption.
 - rewrite DisplayByteStorage.put_lift by(constructor;[apply small_scalar;lia|constructor]).
   rewrite DisplayByteStorage.escaped_decoded with(cs:=cs)by assumption;cbn[option_map].
   rewrite DisplayByteStorage.put_lift by(constructor;[apply small_scalar;lia|constructor]);reflexivity.
Qed.
Lemma decimal_scalars n:Forall ScanUtf8Roundtrip.Scalar(ScanDecimalRender.digits n).
Proof.
 eapply Forall_impl with(P:=fun c=>48<=c<=57);[intros c C;apply small_scalar;lia|apply ScanDecimalRender.digits_range].
Qed.
Lemma decimal_decoded n:Scan.decodeUTF8(ScanDecimalRender.reprBytes n)=Some(ScanDecimalRender.digits n).
Proof. apply ScanUtf8Roundtrip.list_roundtrip;apply decimal_scalars. Qed.
Theorem step_lift a c:Good c->step(liftPair a)c=Some(liftPair(DisplayName.step a c)).
Proof.
 destruct a as[a first];intro Valid;unfold step,liftPair;cbn[fst snd].
 assert(Dot:Forall ScanUtf8Roundtrip.Scalar[46])by(constructor;[apply small_scalar;lia|constructor]).
 destruct first;destruct c;cbn[DisplayName.step fst snd].
 - rewrite component_lift by exact Valid;reflexivity.
 - rewrite DisplayByteStorage.chars_decoded with(cs:=ScanDecimalRender.digits n)by apply decimal_decoded;reflexivity.
 - rewrite DisplayByteStorage.put_lift by exact Dot;rewrite component_lift by exact Valid;reflexivity.
 - rewrite DisplayByteStorage.put_lift by exact Dot.
   rewrite DisplayByteStorage.chars_decoded with(cs:=ScanDecimalRender.digits n)by apply decimal_decoded;reflexivity.
Qed.
Theorem fold_lift cs a:Forall Good cs->fold cs(liftPair a)=Some(liftPair(fold_left DisplayName.step cs a)).
Proof.
 intros Valid;revert a;induction Valid as[|c cs Head Tail IH];intro a;[reflexivity|].
 cbn[fold fold_left];rewrite step_lift by assumption;apply IH.
Qed.
Lemma components n:forall acc,ExportNameValidity.validName n->Forall Good acc->Forall Good(DisplayName.componentList n acc).
Proof.
 induction n as[|p IH bytes|p IH k];intros acc Valid Tail;cbn[DisplayName.componentList];[assumption| |].
 - destruct Valid as[Prefix Bytes];apply IH;[assumption|constructor;assumption].
 - apply IH;[assumption|constructor;[exact I|assumption]].
Qed.
Theorem rendered n:ExportNameValidity.validName n->render n=Some(StringStorage.Encoded(DisplayName.render n)).
Proof.
 intro Valid;destruct n as[|p bytes|p k];[reflexivity| |].
 all:unfold render;change(DisplayByteStorage.empty,true)with(liftPair(DisplayAccumulator.empty,true)).
 all:rewrite fold_lift by(apply components;[exact Valid|constructor]).
 all:cbn[option_map liftPair fst snd];rewrite DisplayByteStorage.finish_lift;reflexivity.
Qed.
End DisplayByteName.
Print Assumptions DisplayByteName.rendered.
