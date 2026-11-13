(** Arithmetic meaning of the emitter bytes.  Masks and shifts are
    reduced from the actual finite-word operators, with explicit no-wrap bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps AguaLFrontUtf8Model.
Import ListNotations X64Words X64CompilerBin AguaLArenaHandleBitOps AguaLFrontUtf8Model.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Arithmetic.
Local Opaque word byte U W add sub.
Theorem utf8_tail_value cp shift : 0<=shift<64 ->
  U(utf8TailWord cp shift)=128+(U cp/2^shift) mod 64.
Proof.
  intro Shift;unfold utf8TailWord;rewrite add_unsigned.
  rewrite(word_constant_value 128) by (unfold wordModulus;lia).
  change 63 with (Z.ones 6).
  rewrite word_and_ones by (cbn;unfold wordModulus;lia).
  rewrite U_W;change(2^6) with 64.
  assert (Middle:U(if shift =? 0 then cp else evalBin BShr cp (W shift))=U cp/2^shift).
  { destruct(shift =? 0) eqn:Zero.
    - apply Z.eqb_eq in Zero;subst shift;cbn;rewrite Z.div_1_r;reflexivity.
    - apply word_shift_value;exact Shift. }
  rewrite Middle.
  pose proof(Z.mod_pos_bound (U cp/2^shift) 64 ltac:(lia)) as Digit.
  rewrite (Z.mod_small ((U cp/2^shift) mod 64) wordModulus) by (unfold wordModulus;lia).
  apply Z.mod_small;unfold wordModulus;lia.
Qed.
Theorem utf8_lead_value cp prefix shift : 0<=shift<64 ->
  0<=prefix<wordModulus -> prefix+U cp/2^shift<wordModulus ->
  U(utf8LeadWord cp prefix shift)=prefix+U cp/2^shift.
Proof.
  intros Shift Prefix Bound;unfold utf8LeadWord;rewrite add_unsigned,
    (word_constant_value prefix Prefix),(word_shift_value cp shift Shift).
  apply Z.mod_small;split;[|exact Bound].
  assert(Positive:0<2^shift) by (apply Z.pow_pos_nonneg;lia).
  assert(Nonnegative:0<=U cp/2^shift) by (apply Z.div_pos;[apply(U_range cp)|lia]).
  lia.
Qed.
Lemma utf8_lead_unicode cp prefix shift : U cp<1114112 -> 0<=prefix<=240 -> 0<=shift<64 ->
  U(utf8LeadWord cp prefix shift)=prefix+U cp/2^shift.
Proof.
  intros Unicode Prefix Shift;apply utf8_lead_value;[exact Shift|unfold wordModulus;lia|].
  assert(Positive:0<2^shift) by (apply Z.pow_pos_nonneg;lia).
  assert(Smaller:U cp/2^shift<=U cp).
  { apply Z.div_le_upper_bound;[lia|pose proof(U_range cp);nia]. }
  unfold wordModulus;lia.
Qed.
Definition utf8BytesZ n :=
  if n <? 128 then [n] else if n <? 2048 then [192+n/64;128+n mod 64]
  else if n <? 65536 then [224+n/4096;128+(n/64) mod 64;128+n mod 64]
  else [240+n/262144;128+(n/4096) mod 64;128+(n/64) mod 64;128+n mod 64].
Theorem utf8_words_arithmetic cp : U cp<1114112 -> map U(utf8Words cp)=utf8BytesZ(U cp).
Proof.
  intro Unicode;unfold utf8Words,utf8BytesZ.
  rewrite(word_constant_value 128),(word_constant_value 2048),(word_constant_value 65536)
    by (unfold wordModulus;lia).
  destruct(U cp <? 128), (U cp <? 2048), (U cp <? 65536);cbn [map];try reflexivity;
    rewrite !utf8_tail_value by lia;
    rewrite !utf8_lead_unicode by lia;
    cbn;rewrite Z.div_1_r;reflexivity.
Qed.
Print Assumptions utf8_words_arithmetic.
End AguaLFrontUtf8Arithmetic.
