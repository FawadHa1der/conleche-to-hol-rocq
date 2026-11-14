(** Physical escape results erase to the exact source decoder, including
    rejected escapes and the unconsumed suffix of surrogate lookahead. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontEscapeModel AguaLFrontPhysicalEscape ScanEscapeStep ScanFastEscapeOne ScanFastContinuation
 ScanFastEscapeSource ScanFastEscapeBounds ScanFastEscapeRange.
Import ListNotations X64Words AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontEscapeModel AguaLFrontPhysicalEscape.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceEscapeResult.
Definition eraseEscapeWords (bytes:list nat) (values:list word) := match values with
 | [ok;cp;next]=>if eqb ok(W 0)then None else Some(Z.to_nat(U cp),skipn(Z.to_nat(U next))bytes)
 | _=>None end.
Local Opaque word U W eqb.
Lemma erase_indexed_escape bytes index : Z.of_nat(List.length bytes)<wordModulus ->
 eraseEscapeWords bytes(indexedEscapeWords(ScanFastEscapeOne.escape bytes index))=
 ScanFastEscapeSource.erase bytes(ScanFastEscapeOne.escape bytes index).
Proof.
 intro Size;destruct(ScanFastEscapeOne.escape bytes index)as[[cp next]|]eqn:Run.
 - pose proof(ScanFastEscapeRange.success bytes index cp next Run)as CP;
   pose proof(ScanFastEscapeBounds.success bytes index cp next Run)as Next.
   cbn[eraseEscapeWords indexedEscapeWords ScanFastEscapeSource.erase option_map ScanFastContinuation.readout fst snd].
   change(eqb(W 1)(W 0))with false;cbn.
   rewrite(word_constant_value cp)by(unfold wordModulus;lia).
   rewrite(word_constant_value(Z.of_nat next))by lia;rewrite Nat2Z.id;reflexivity.
 - reflexivity.
Qed.
Theorem physical_escape_after_slash m ending index d rest :
 Z.of_nat ending<wordModulus -> Z.of_nat(index+11)<wordModulus ->
 skipn(Datatypes.S index)(firstn ending(frontInput m))=d::rest ->
 eraseEscapeWords(firstn ending(frontInput m))
  (escapeOneModel m(W(Z.of_nat ending))(W(Z.of_nat index)))=
 ScanEscapeStep.afterSlash d rest.
Proof.
 intros End Room Suffix;rewrite physical_escape_indexed by assumption.
 rewrite erase_indexed_escape.
 - apply ScanFastEscapeSource.afterSlash;exact Suffix.
 - rewrite firstn_length;pose proof(Nat.le_min_l ending(List.length(frontInput m)));lia.
Qed.
Print Assumptions physical_escape_after_slash.
End AguaLFrontSourceEscapeResult.
