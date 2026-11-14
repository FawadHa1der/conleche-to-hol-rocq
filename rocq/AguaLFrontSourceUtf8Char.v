(** Complete actual UTF8 character invocation agrees with the pinned
    library one-character decoder on the supplied physical input window. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharCode
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharExecution AguaLFrontUtf8CharInput
  AguaLFrontUtf8CharScalar AguaLFrontUtf8CharRange AguaLFrontUtf8CharDecode
  AguaLFrontSourceUtf8CharScalar ScanUtf8List.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharCode
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharExecution AguaLFrontUtf8CharInput
  AguaLFrontUtf8CharScalar AguaLFrontUtf8CharRange AguaLFrontUtf8CharDecode AguaLFrontSourceUtf8CharScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8Char.
Definition sourceCharPair input:=match ScanUtf8List.step input with
  |None=>(W 0,W 0)|Some(cp,size)=>(W(Z.of_nat cp),W(Z.of_nat size))end.
Local Opaque word U W.
Lemma char_pair_source input : Forall(fun c=>(c<256)%nat)input ->
  charScalarWords(charScalar input)=sourceCharPair input.
Proof.
  intro Bytes;unfold sourceCharPair;rewrite <-(char_scalar_source input Bytes).
  destruct(charScalar input)as[[cp size]|]eqn:Scalar;[|reflexivity].
  destruct(char_scalar_range input cp size Scalar)as[Value[Size Length]].
  cbn[charScalarWords scalarReadout option_map];rewrite !Z2Nat.id by lia;reflexivity.
Qed.
Theorem utf8_char_source_model m index ending : U index<U ending ->
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U ending+4<wordModulus ->
  utf8CharModel m index ending=sourceCharPair(frontRemaining m ending index).
Proof. intros Order End Room;rewrite utf8_char_scalar by assumption;apply char_pair_source;apply utf8_char_input_bound. Qed.
Theorem utf8_char_source_invoke p fuel name state index ending values final :
  lookup p name=Some exactUtf8Char -> U index<U ending ->
  U ending<=Z.of_nat(List.length(bytes(heap state)243)) -> U ending+4<wordModulus ->
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  values=[fst(sourceCharPair(frontRemaining(heap state)ending index));
    snd(sourceCharPair(frontRemaining(heap state)ending index))] /\ final=state.
Proof.
  intros Lookup Order End Room Run;destruct(utf8_char_invoke p fuel name state index ending values final Lookup Run)as[Values Final].
  rewrite utf8_char_source_model in Values by assumption;auto.
Qed.
Print Assumptions utf8_char_source_invoke.
End AguaLFrontSourceUtf8Char.
