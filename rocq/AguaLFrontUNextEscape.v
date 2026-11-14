(** The validator's Unicode cursor is exactly the already verified full
    escape decoder's surrogate cursor, with no decoding result assumed. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexModel AguaLFrontEscapeModel AguaLFrontUNextCode.
Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexModel AguaLFrontEscapeModel AguaLFrontUNextCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUNextEscape.
Lemma u_next_offset index n : add(add index(W 6))(W n)=add index(add(W 6)(W n)).
Proof. apply add_assoc. Qed.
Local Opaque word U W add.
Theorem u_next_escape m ending index high : uNextModel m ending index high=
  if(U high<?U(W 55296))||(U(W 57344)<=?U high)then add index(W 6)else
  if U(W 56320)<=?U high then add index(W 6)else snd(escapeSurModel m ending index high).
Proof.
  unfold uNextModel,escapeSurModel;rewrite !u_next_offset.
  change(add(W 6)(W 1))with(W 7);change(add(W 6)(W 2))with(W 8);
    change(add(W 6)(W 3))with(W 9);change(add(W 6)(W 6))with(W 12).
  destruct((U high<?U(W 55296))||(U(W 57344)<=?U high)),(U(W 56320)<=?U high);try reflexivity.
  destruct(eqb(frontByteAt m ending(add index(W 6)))(W 92)&&
    (eqb(frontByteAt m ending(add index(W 7)))(W 117)&&
    (eqb(frontByteAt m ending(add index(W 8)))(W 100)||eqb(frontByteAt m ending(add index(W 8)))(W 68))));[|reflexivity].
  destruct(frontHex3Model m ending(add index(W 9)))as[low|];[|reflexivity].
  destruct(U(W 3072)<=?U low)eqn:A,(U low<?U(W 3072))eqn:B;try reflexivity;
    apply Z.leb_le in A||apply Z.leb_gt in A;apply Z.ltb_lt in B||apply Z.ltb_ge in B;lia.
Qed.
Print Assumptions u_next_escape.
End AguaLFrontUNextEscape.
