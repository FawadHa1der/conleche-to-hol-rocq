(** Source OwnerParse.readWin over an explicit finite supply of read results.
    None means another read is required; a returned suffix is not read yet. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Frontend ExportLastNewline ExportSerialChunks.
Import ListNotations.
Unset Implicit Arguments.
Module ExportReadWindow.
Record Window:=mkWindow{buffers:list(list nat);pending:list nat;ended:bool}.
Definition carried(pending prefix:list nat):=match pending with[]=>prefix|_=>pending++prefix end.
Fixpoint run m acc tail eof(reads:list(list nat)):option(Window*list(list nat)):=
 if eof||(m<=?length acc)then Some(mkWindow acc tail eof,reads)else
 match reads with
 |[]=>None|buffer::rest=>match buffer with
   |[]=>Some(mkWindow acc tail true,rest)
   |_=>match ExportLastNewline.below buffer(length buffer)with
     |None=>run m acc(tail++buffer)false rest
     |Some k=>run m(acc++[carried tail(firstn(S k)buffer)])(skipn(S k)buffer)false rest end end end.
Lemma carried_append tail prefix:carried tail prefix=tail++prefix.
Proof. destruct tail;reflexivity. Qed.
Lemma cut_bytes acc tail buffer k:
 concatBytes(acc++[carried tail(firstn(S k)buffer)])++skipn(S k)buffer=
 concatBytes acc++tail++buffer.
Proof.
 rewrite ExportSerialChunks.concat_append;cbn[concatBytes];rewrite app_nil_r,carried_append.
 rewrite <-!app_assoc;rewrite firstn_skipn;reflexivity.
Qed.
Theorem bytes reads:forall m acc tail eof window rest,run m acc tail eof reads=Some(window,rest)->
 concatBytes acc++tail++concatBytes reads=
 concatBytes(buffers window)++pending window++concatBytes rest.
Proof.
 induction reads as[|buffer reads IH];intros m acc tail eof window rest;cbn[run];
 destruct(eof||(m<=?length acc))eqn:Done;intro Run.
 - inversion Run;reflexivity.
 - discriminate.
 - inversion Run;reflexivity.
 - destruct buffer as[|b buffer].
   + inversion Run;reflexivity.
   + destruct(ExportLastNewline.below(b::buffer)(length(b::buffer)))as[k|]eqn:Cut.
     * specialize(IH _ _ _ _ _ _ Run);rewrite !app_assoc in IH|-*.
       rewrite cut_bytes in IH;cbn[concatBytes];rewrite !app_assoc in IH|-*;exact IH.
     * specialize(IH _ _ _ _ _ _ Run);cbn[concatBytes];rewrite !app_assoc in IH|-*;exact IH.
Qed.
Theorem tail_no_newline reads:forall m acc tail eof window rest,~In 10 tail->
 run m acc tail eof reads=Some(window,rest)->~In 10(pending window).
Proof.
 induction reads as[|buffer reads IH];intros m acc tail eof window rest Tail;cbn[run];
 destruct(eof||(m<=?length acc))eqn:Done;intro Run.
 - inversion Run;exact Tail.
 - discriminate.
 - inversion Run;exact Tail.
 - destruct buffer as[|b buffer].
   + inversion Run;exact Tail.
   + destruct(ExportLastNewline.below(b::buffer)(length(b::buffer)))as[k|]eqn:Cut.
     * eapply IH;[exact(proj1(proj2(proj2(ExportLastNewline.split _ _ Cut))))|exact Run].
     * eapply IH;[|exact Run];intro Member;apply in_app_or in Member as[Member|Member].
       -- exact(Tail Member).
       -- exact(ExportLastNewline.no_newline _ Cut Member).
Qed.
End ExportReadWindow.
Print Assumptions ExportReadWindow.bytes.
Print Assumptions ExportReadWindow.tail_no_newline.
