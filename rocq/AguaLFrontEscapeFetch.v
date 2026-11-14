(** Scalar reads at exact modular word offsets.  The bridge to natural bounded
    input indices is separate and carries the required no-wrap premises. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLFrontByteIn AguaLFrontHexModel AguaLFrontHexScalar
 AguaLArenaPoolReadback.
Import X64Words AguaLFrontByteIn AguaLFrontHexModel AguaLFrontHexScalar AguaLArenaPoolReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeFetch.
Definition escapeFetch m ending index offset := U(frontByteAt m ending(add index(W offset))).
Local Opaque word U W add frontByteAt.
Lemma escape_fetch_hex3 m ending index offset :
 option_map U(frontHex3Model m ending(add index(W offset)))=
 hexScalar3 (escapeFetch m ending index offset)(escapeFetch m ending index(offset+1))
  (escapeFetch m ending index(offset+2)).
Proof.
 rewrite front_hex3_scalar;unfold escapeFetch;rewrite !add_assoc,!add_word_constants;reflexivity.
Qed.
Lemma escape_fetch_hex4 m ending index offset :
 option_map U(frontHex4Model m ending(add index(W offset)))=
 hexScalar4 (escapeFetch m ending index offset)(escapeFetch m ending index(offset+1))
  (escapeFetch m ending index(offset+2))(escapeFetch m ending index(offset+3)).
Proof.
 rewrite front_hex4_scalar;unfold escapeFetch;rewrite !add_assoc,!add_word_constants;reflexivity.
Qed.
Print Assumptions escape_fetch_hex4.
End AguaLFrontEscapeFetch.
