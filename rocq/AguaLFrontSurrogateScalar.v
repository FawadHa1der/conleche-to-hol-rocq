(** The physical surrogate helper agrees with the cursor-relative scalar
    decoder, including its replacement value and non-consuming fallback. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontHexModel
 AguaLFrontEscapeModel AguaLFrontSurrogateArithmetic AguaLFrontEscapeScalar AguaLFrontEscapeFetch.
Import X64Words AguaLArenaHandleBitOps AguaLFrontHexModel AguaLFrontEscapeModel
 AguaLFrontSurrogateArithmetic AguaLFrontEscapeScalar AguaLFrontEscapeFetch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSurrogateScalar.
Local Opaque word U W add.
Theorem escape_surrogate_scalar m ending index high :
 escapeSurModel m ending index high=
 let result:=escapeSurScalar(escapeFetch m ending index)(U high) in
 (W(fst result),add index(W(snd result))).
Proof.
 unfold escapeSurScalar.
 change 10 with (9+1);change 11 with (9+2).
 rewrite <-escape_fetch_hex3.
 unfold escapeSurModel,escapeFetch,eqb.
 rewrite (word_constant_value 92),(word_constant_value 117),(word_constant_value 100),
  (word_constant_value 68),(word_constant_value 3072) by (unfold wordModulus;lia).
 destruct((_=?92)&&((_=?117)&&((_=?100)||(_=?68))));[|reflexivity].
 destruct(frontHex3Model m ending(add index(W 9)))as[low|];[|reflexivity].
 cbn[option_map];destruct(U low<?3072);[reflexivity|].
 cbn[fst snd];f_equal;rewrite <-escape_pair_arithmetic; symmetry;apply W_U.
Qed.
Print Assumptions escape_surrogate_scalar.
End AguaLFrontSurrogateScalar.
