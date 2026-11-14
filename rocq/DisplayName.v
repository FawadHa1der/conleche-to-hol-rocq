(** Character-list name display over the port's UTF8-byte name components.
    Successful UTF8 decoding supplies the source String character sequence. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ScanTypes Scan ScanDecimalRender DisplayAccumulator DisplayEscape DisplayIdentifier.
Import ListNotations DisplayAccumulator.
Unset Implicit Arguments.
Module DisplayName.
Definition characters b:=match Scan.decodeUTF8 b with Some cs=>cs|None=>[]end.
Definition component a s:=if DisplayIdentifier.idShaped s then chars a s else
  piece(DisplayEscape.escaped(piece a[171]0)187 s)[187]0.
Fixpoint componentList(n:Name)(acc:list(ScanTypes.Bytes+nat)):=match n with
  |NAnon=>acc|NStr p s=>componentList p(inl s::acc)|NNum p k=>componentList p(inr k::acc)end.
Definition step(a:Acc*bool)(c:ScanTypes.Bytes+nat):Acc*bool:=
  let '(a,first):=a in let a:=if first then a else piece a[46]1 in
  match c with
  |inl s=>(component a(characters s),false)
  |inr k=>(chars a(ScanDecimalRender.digits k),false)end.
Definition body n:=fst(fold_left step(componentList n[])(empty,true)).
Definition render n:=match n with
  |NAnon=>ScanTypes.bytes("[anonymous]"%string)|_=>finish(body n)end.
Theorem component_valid a s:Valid a->Valid(component a s).
Proof.
 intro V;unfold component;destruct(DisplayIdentifier.idShaped s).
 - apply chars_valid;assumption.
 - apply piece_valid;apply DisplayEscape.escaped_valid;apply piece_valid;assumption.
Qed.
Theorem componentList_append n acc:componentList n acc=componentList n[]++acc.
Proof.
 revert acc;induction n as[|p IH s|p IH k];intros acc;cbn[componentList];[reflexivity| |].
 all:rewrite(IH(_::acc)),(IH[_]);rewrite <-app_assoc;reflexivity.
Qed.
Lemma step_valid a c:Valid(fst a)->Valid(fst(step a c)).
Proof.
 destruct a as[a first];intro V;unfold step;destruct first;destruct c;cbn.
 - apply component_valid;assumption.
 - apply chars_valid;assumption.
 - apply component_valid;apply piece_valid;assumption.
 - apply chars_valid;apply piece_valid;assumption.
Qed.
Lemma fold_valid cs a:Valid(fst a)->Valid(fst(fold_left step cs a)).
Proof.
 revert a;induction cs as[|c cs IH];intros a V;cbn[fold_left];[assumption|].
 apply IH;apply step_valid;assumption.
Qed.
Theorem body_valid n:Valid(body n).
Proof. unfold body;apply fold_valid;apply empty_valid. Qed.
Theorem body_cap n:List.length(out(body n))<=512.
Proof. pose proof(body_valid n)as[H B];unfold maxLen in B;lia. Qed.
Theorem characters_representation bytes cs:Scan.decodeUTF8 bytes=Some cs->characters bytes=cs.
Proof. intro H;unfold characters;rewrite H;reflexivity. Qed.
End DisplayName.
Print Assumptions DisplayName.body_cap.
Print Assumptions DisplayName.characters_representation.
