(** The validator advances exactly as the full physical escape decoder.
    This equality includes malformed escapes, ordinary escapes, and every
    Unicode replacement and paired-surrogate path. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexModel
  AguaLFrontEscapeModel AguaLFrontUNextCode AguaLFrontUNextEscape AguaLFrontUnescapeCode.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexModel
  AguaLFrontEscapeModel AguaLFrontUNextCode AguaLFrontUNextEscape AguaLFrontUnescapeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeCursor.
Definition escapeCursor values:=match values with
  |[ok;cp;next]=>if eqb ok(W 0)then None else Some next|_=>None end.
Local Opaque word U W add eqb frontByteAt frontHex4Model escapeSurModel.
Theorem unescape_decode_cursor m ending index :
  unescapeDecodeModel m ending index=escapeCursor(escapeOneModel m ending index).
Proof.
  unfold unescapeDecodeModel,unescapeSimpleModel,escapeOneModel.
  generalize(frontByteAt m ending(add index(W 1)));intro c.
  repeat first[progress cbn[orb andb negb escapeCursor]
    |progress change(eqb(W 1)(W 0))with false
    |progress rewrite X64Words.eqb_refl
    |reflexivity
    |match goal with|-context[eqb c(W ?n)]=>destruct(eqb c(W n))eqn:? end].
  destruct(frontHex4Model m ending(add index(W 2)))as[high|]eqn:Hex;
    cbn[escapeCursor];try rewrite X64Words.eqb_refl;try reflexivity.
  rewrite u_next_escape.
  destruct((U high<?U(W 55296))||(U(W 57344)<=?U high));cbn[escapeCursor];
    try change(eqb(W 1)(W 0))with false;try reflexivity.
  destruct(U(W 56320)<=?U high);cbn[escapeCursor];
    try change(eqb(W 1)(W 0))with false;try reflexivity.
  destruct(escapeSurModel m ending index high)as[cp next];cbn[escapeCursor];
    change(eqb(W 1)(W 0))with false;reflexivity.
Qed.
Print Assumptions unescape_decode_cursor.
End AguaLFrontUnescapeCursor.
