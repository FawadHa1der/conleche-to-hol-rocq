(** Pointwise source UTF-8 bytes in the physical pool after the real
    emitter's checked stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList
  AguaLFrontUtf8Model AguaLFrontUtf8ReadResult AguaLFrontSourceUtf8 Scan.
Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontUtf8Model
  AguaLFrontUtf8ReadResult AguaLFrontSourceUtf8.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8Read.
Local Opaque word byte U W add sub utf8Words.
Lemma source_utf8_word_at cp n : U cp<1114112 ->
  U(getD(W 0)(utf8Words cp)(Z.of_nat n))=
    Z.of_nat(nth n(Scan.utf8Of(Z.to_nat(U cp)))0%nat).
Proof.
  intro Unicode;rewrite getD_natural.
  assert(Byte:nth n(map U(utf8Words cp))(U(W 0))=
    nth n(map Z.of_nat(Scan.utf8Of(Z.to_nat(U cp))))(Z.of_nat 0))
    by exact(f_equal(fun xs=>nth n xs 0)(front_utf8_source cp Unicode)).
  rewrite (@map_nth word Z U (utf8Words cp)(W 0)n)in Byte.
  rewrite (@map_nth nat Z Z.of_nat (Scan.utf8Of(Z.to_nat(U cp)))0%nat n)in Byte.
  exact Byte.
Qed.
Theorem utf8_put_source_byte m top count cp advanced final x n :
  Utf8CursorFits top count cp -> utf8PutModel m top count cp=Some(advanced,final) ->
  U cp<1114112 -> (n<List.length(utf8Words cp))%nat ->
  U x=U(add top count)-U(utf8Base top)+Z.of_nat n ->
  U(readWord final(tierA 0(utf8Tier top))x)=
    Z.of_nat(nth n(Scan.utf8Of(Z.to_nat(U cp)))0%nat).
Proof.
  intros Fits Run Unicode Within Address.
  rewrite(utf8_put_read_value m top count cp advanced final x Fits Run)by lia.
  replace(U x-(U(add top count)-U(utf8Base top)))with(Z.of_nat n)by lia.
  apply source_utf8_word_at;exact Unicode.
Qed.
Print Assumptions utf8_put_source_byte.
End AguaLFrontSourceUtf8Read.
