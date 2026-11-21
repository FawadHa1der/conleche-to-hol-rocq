(** Exact arithmetic of the original nat_mad limb update. The high product
    plus the unsigned-overflow comparison is a full mathematical carry. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin.
Import X64Words X64CompilerBin.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatMadArithmetic.
Definition madLow x multiplier carry:=add(mul x multiplier)carry.
Definition madCarry x multiplier carry:=add(evalBin BMulHi x multiplier)
 (if U(madLow x multiplier carry)<?U carry then W 1 else W 0).
Lemma low_add_carry modulus x c:0<modulus->0<=x<modulus->0<=c<modulus->
 x+c=(x+c)mod modulus+modulus*(if(x+c)mod modulus<?c then 1 else 0).
Proof.
 intros Positive X C;destruct(Z_lt_ge_dec(x+c)modulus)as[Small|Large].
 - rewrite Z.mod_small by lia;rewrite(proj2(Z.ltb_ge _ _))by lia;ring.
 - assert(Mod:(x+c)mod modulus=x+c-modulus).
   { replace(x+c)with((x+c-modulus)+1*modulus)at 1 by ring;rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
   rewrite Mod;rewrite(proj2(Z.ltb_lt _ _))by lia;ring.
Qed.
Theorem nat_mad_limb x multiplier carry:
 U(madLow x multiplier carry)+wordModulus*U(madCarry x multiplier carry)=U x*U multiplier+U carry.
Proof.
 pose proof(U_range x)as X;pose proof(U_range multiplier)as Y;pose proof(U_range carry)as C.
 assert(M:0<wordModulus)by reflexivity.
 set(p:=U x*U multiplier).
 assert(P:0<=p<wordModulus*wordModulus)by(unfold p;nia).
 assert(L:0<=p mod wordModulus<wordModulus)by(apply Z.mod_pos_bound;exact M).
 assert(H:0<=p/wordModulus<wordModulus).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
 pose proof(Z.div_mod p wordModulus ltac:(lia))as Divide.
 pose proof(low_add_carry wordModulus(p mod wordModulus)(U carry)M L C)as Add.
 assert(Low:U(madLow x multiplier carry)=(p mod wordModulus+U carry)mod wordModulus).
 { unfold madLow;rewrite add_unsigned,mul_unsigned;reflexivity. }
 set(bit:=if (p mod wordModulus+U carry)mod wordModulus<?U carry then 1 else 0)in *.
 assert(Bit:0<=bit<=1)by(unfold bit;destruct Z.ltb;lia).
 assert(CarryBound:0<=p/wordModulus+bit<wordModulus).
 { assert(Sum:0<=p+U carry<wordModulus*wordModulus)by(unfold p;nia).
   pose proof(Z.mod_pos_bound(p mod wordModulus+U carry)wordModulus M);nia. }
 assert(High:U(evalBin BMulHi x multiplier)=p/wordModulus).
 { cbn[evalBin];rewrite U_W;apply Z.mod_small;exact H. }
 assert(B:U(if (p mod wordModulus+U carry)mod wordModulus<?U carry then W 1 else W 0)=bit).
 { unfold bit;destruct Z.ltb;reflexivity. }
 unfold madCarry;rewrite add_unsigned,High,Low,B,(Z.mod_small _ _ CarryBound);unfold p in *;nia.
Qed.
End AguaLFrontNatMadArithmetic.
Print Assumptions AguaLFrontNatMadArithmetic.nat_mad_limb.
