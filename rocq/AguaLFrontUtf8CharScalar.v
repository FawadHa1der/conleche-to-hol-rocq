(** Scalar branch model of the real UTF8 character decoder. Invalid
    prefixes return no value; success carries the exact codepoint and size. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharScalar.
Definition badContinuation c:=(c<?128)||(192<=?c).
Definition value2 a b:=(a mod 32)*64+b mod 64.
Definition value3 a b c:=(a mod 16)*4096+(b mod 64)*64+c mod 64.
Definition value4 a b c d:=(a mod 8)*262144+(b mod 64)*4096+(c mod 64)*64+d mod 64.
Definition charScalar(input:list nat):option(Z*Z):=match input with
 | []=>None|a::rest=>let a:=Z.of_nat a in
 if a<?128 then Some(a,1)else if a<?194 then None else
 if a<?224 then match rest with
 | []=>None|b::_=>let b:=Z.of_nat b in if badContinuation b then None else Some(value2 a b,2)end
 else if a<?240 then match rest with
 | b::c::_=>let b:=Z.of_nat b in let c:=Z.of_nat c in
   if badContinuation b||badContinuation c then None else let v:=value3 a b c in
   if (v<?2048)||((55296<=?v)&&(v<?57344))then None else Some(v,3)
 | _=>None end
 else if a<?245 then match rest with
 | b::c::d::_=>let b:=Z.of_nat b in let c:=Z.of_nat c in let d:=Z.of_nat d in
   if badContinuation b||(badContinuation c||badContinuation d)then None else let v:=value4 a b c d in
   if (v<?65536)||(1114111<?v)then None else Some(v,4)
 | _=>None end
 else None end.
End AguaLFrontUtf8CharScalar.
