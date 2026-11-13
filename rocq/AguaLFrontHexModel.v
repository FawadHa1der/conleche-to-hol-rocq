(** Physical-input hexadecimal models retain word addition and bit assembly. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexModel.
Definition frontHex3Model m ending index :=
  match frontHexNibble(frontByteAt m ending index),
        frontHexNibble(frontByteAt m ending (add index (W 1))),
        frontHexNibble(frontByteAt m ending (add index (W 2))) with
  | Some a,Some b,Some c=>Some(evalBin BOr (evalBin BOr (evalBin BShl a (W 8)) (evalBin BShl b (W 4))) c)
  | _,_,_=>None end.
Definition frontHex4Model m ending index :=
  match frontHexNibble(frontByteAt m ending index),
        frontHexNibble(frontByteAt m ending (add index (W 1))),
        frontHexNibble(frontByteAt m ending (add index (W 2))),
        frontHexNibble(frontByteAt m ending (add index (W 3))) with
  | Some a,Some b,Some c,Some d=>Some(evalBin BOr (evalBin BOr (evalBin BOr
      (evalBin BShl a (W 12)) (evalBin BShl b (W 8))) (evalBin BShl c (W 4))) d)
  | _,_,_,_=>None end.
End AguaLFrontHexModel.
