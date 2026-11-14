(** The actual forward-progress check excludes wrapped escape cursors.
    Consequently emitted UTF-8 length is bounded by the physical advance. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontEscapeModel
  AguaLFrontEscapeScalar AguaLFrontEscapeScalarFacts AguaLFrontEscapeFetch
  AguaLFrontEscapeScalarRefinement AguaLFrontEscapeOutputSize AguaLFrontUtf8Model.
Import ListNotations X64Words AguaLArenaHandleBitOps AguaLFrontEscapeModel
  AguaLFrontEscapeScalar AguaLFrontEscapeScalarFacts AguaLFrontEscapeFetch
  AguaLFrontEscapeScalarRefinement AguaLFrontEscapeOutputSize AguaLFrontUtf8Model.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeProgressSize.
Local Opaque word byte U W add eqb.
Lemma forward_add_unsigned index amount : 0<=amount<wordModulus ->
  U index<U(add index(W amount)) -> U(add index(W amount))=U index+amount.
Proof.
  intros Amount Forward;rewrite add_unsigned,(word_constant_value amount Amount)in *.
  destruct(Z_lt_ge_dec(U index+amount)wordModulus)as[Small|Wrap].
  - apply Z.mod_small;pose proof(U_range index);lia.
  - assert(Mod:(U index+amount)mod wordModulus=U index+amount-wordModulus).
    { symmetry;apply Z.mod_unique with(q:=1);[left|];pose proof(U_range index);lia. }
    rewrite Mod in Forward;lia.
Qed.
Theorem escape_one_progress_size m ending index ok cp next :
  escapeOneModel m ending index=[ok;cp;next] -> eqb ok(W 0)=false -> U index<U next ->
  Z.of_nat(List.length(utf8Words cp))<=U next-U index /\
  (U next-U index=2 \/ U next-U index=6 \/ U next-U index=12).
Proof.
  rewrite escape_one_scalar;unfold escapeScalarWords.
  destruct(escapeOneScalar(escapeFetch m ending index))as[[value consumed]|]eqn:Decode.
  - intros Model Valid Forward;injection Model as OK CP Next;subst ok cp next.
    pose proof(escape_scalar_consumed (escapeFetch m ending index)value consumed Decode)as Length.
    assert(Range:0<=consumed<wordModulus)by(unfold wordModulus;lia).
    rewrite(forward_add_unsigned index consumed Range Forward).
    pose proof(escape_output_size (escapeFetch m ending index)value consumed Decode)as Size.
    split;[lia|lia].
  - intros Model Valid Forward;injection Model as OK CP Next;subst ok.
    rewrite X64Words.eqb_refl in Valid;discriminate.
Qed.
Print Assumptions escape_one_progress_size.
End AguaLFrontEscapeProgressSize.
