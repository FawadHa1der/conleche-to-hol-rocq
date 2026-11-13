(** Word-exact JSON escape decoding over the actual physical input. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeModel.
Definition escapePairWord high low := add (add (evalBin BShl (evalBin BAnd high (W 1023)) (W 10))
  (evalBin BAnd low (W 1023))) (W 65536).
Definition escapeSurModel m ending index high :=
  if eqb(frontByteAt m ending (add index (W 6)))(W 92) &&
    (eqb(frontByteAt m ending (add index (W 7)))(W 117) &&
    (eqb(frontByteAt m ending (add index (W 8)))(W 100) || eqb(frontByteAt m ending (add index (W 8)))(W 68)))
  then match frontHex3Model m ending (add index (W 9)) with
    | Some low=>if U low <? U(W 3072) then (W 65533,add index (W 6))
      else (escapePairWord high low,add index (W 12))
    | None=>(W 65533,add index (W 6)) end
  else (W 65533,add index (W 6)).
Definition escapeOneModel m ending index :=
  let c:=frontByteAt m ending (add index (W 1)) in
  if eqb c (W 34) || (eqb c (W 92) || eqb c (W 47)) then [W 1;c;add index (W 2)]
  else if eqb c (W 98) then [W 1;W 8;add index (W 2)]
  else if eqb c (W 102) then [W 1;W 12;add index (W 2)]
  else if eqb c (W 110) then [W 1;W 10;add index (W 2)]
  else if eqb c (W 114) then [W 1;W 13;add index (W 2)]
  else if eqb c (W 116) then [W 1;W 9;add index (W 2)]
  else if negb(eqb c (W 117)) then [W 0;W 0;W 0]
  else match frontHex4Model m ending (add index (W 2)) with
  | None=>[W 0;W 0;W 0]
  | Some value=>if (U value <? U(W 55296)) || (U(W 57344) <=? U value) then [W 1;value;add index (W 6)]
    else if U(W 56320) <=? U value then [W 1;W 65533;add index (W 6)]
    else let '(cp,next):=escapeSurModel m ending index value in [W 1;cp;next] end.
End AguaLFrontEscapeModel.
