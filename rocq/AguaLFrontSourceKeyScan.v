(** The physical class predicate scans to exactly the source key terminator,
    including escaped/control-byte and unterminated-key failure. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLFrontKeyEndCode ScanTypes ScanCursor ScanCursorKey.
Import ListNotations ScanTypes AguaLFrontKeyEndCode.
Unset Implicit Arguments.
Module AguaLFrontSourceKeyScan.
Theorem key_fuel_scan fuel input j : length input-j<=fuel ->
 ScanCursorKey.keyEndFuel fuel input j=
 let ending:=ScanCursor.skip keyBodyByte input j in
 if ending<?length input then if ScanCursor.byteAt input ending=?34 then ending else 0 else 0.
Proof.
 revert j;induction fuel as[|fuel IH];intros j Enough.
 - cbn[ScanCursorKey.keyEndFuel];rewrite ScanCursor.skip_equation.
   assert(Outside:(j<?length input)=false)by(apply Nat.ltb_ge;lia).
   repeat rewrite Outside;reflexivity.
 - cbn[ScanCursorKey.keyEndFuel];rewrite(ScanCursor.skip_equation keyBodyByte input j).
   destruct(j<?length input)eqn:Inside;[|rewrite Inside;reflexivity].
   apply Nat.ltb_lt in Inside.
   set(c:=ScanCursor.byteAt input j)in *.
   destruct(c=?34)eqn:Quote.
   + apply Nat.eqb_eq in Quote;unfold keyBodyByte;rewrite Quote,Nat.eqb_refl;cbn[orb negb].
     rewrite(proj2(Nat.ltb_lt j(length input))Inside);fold c;rewrite Quote;reflexivity.
   + unfold keyBodyByte;rewrite Quote;cbn[orb].
     destruct(c=?92)eqn:Slash, (c<?32)eqn:Control;cbn[orb negb].
     all:try(rewrite(proj2(Nat.ltb_lt j(length input))Inside);fold c;rewrite Quote;reflexivity).
     apply IH;lia.
Qed.
Theorem key_end_scan input j : ScanCursorKey.keyEnd input j=
 let ending:=ScanCursor.skip keyBodyByte input j in
 if ending<?length input then if ScanCursor.byteAt input ending=?34 then ending else 0 else 0.
Proof. apply key_fuel_scan;reflexivity. Qed.
Print Assumptions key_end_scan.
End AguaLFrontSourceKeyScan.
