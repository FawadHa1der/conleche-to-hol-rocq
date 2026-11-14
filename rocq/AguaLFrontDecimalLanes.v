(** Carry-free lane masking and modular product extraction used by the
    exact read_nat packed decimal implementation. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScalarBitPacking.
Import ScalarBitPacking.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalLanes.
Lemma land_low a c k : 0<=k -> 0<=a<2^k -> 0<=Z.land a c<2^k.
Proof.
 intros K A;assert(Power:0<2^k)by(apply Z.pow_pos_nonneg;lia).
 assert(Mask:Z.land a(Z.ones k)=a)by(rewrite Z.land_ones by lia;apply Z.mod_small;exact A).
 assert(Keep:Z.land(Z.land a c)(Z.ones k)=Z.land a c).
 { rewrite <-Z.land_assoc,(Z.land_comm c(Z.ones k)),Z.land_assoc,Mask;reflexivity. }
 rewrite Z.land_ones in Keep by lia;rewrite <-Keep;apply Z.mod_pos_bound;exact Power.
Qed.
Theorem land_lane k a c x y : 0<=k -> 0<=a<2^k -> 0<=c<2^k ->
 Z.land(a+2^k*x)(c+2^k*y)=Z.land a c+2^k*Z.land x y.
Proof.
 intros K A C.
 replace(a+2^k*x)with(x*2^k+a)by ring;replace(c+2^k*y)with(y*2^k+c)by ring.
 rewrite <-(radix_or x a k K A),<-(radix_or y c k K C).
 rewrite !Z.land_lor_distr_l,!Z.land_lor_distr_r.
 assert(AC:Z.land a(y*2^k)=0).
 { rewrite <-Z.shiftl_mul_pow2 by exact K;apply radix_disjoint;assumption. }
 assert(XC:Z.land(x*2^k)c=0).
 { rewrite Z.land_comm,<-Z.shiftl_mul_pow2 by exact K;apply radix_disjoint;assumption. }
 rewrite AC,XC,Z.lor_0_r,Z.lor_0_l.
 rewrite <-!Z.shiftl_mul_pow2 by exact K;rewrite <-Z.shiftl_land,Z.shiftl_mul_pow2 by exact K.
 rewrite radix_or by(try exact K;apply land_low;assumption);ring.
Qed.
Lemma land_byte a c x y : 0<=a<256 -> 0<=c<256 ->
 Z.land(a+256*x)(c+256*y)=Z.land a c+256*Z.land x y.
Proof. apply(land_lane 8);lia. Qed.
Lemma land_half a c x y : 0<=a<65536 -> 0<=c<65536 ->
 Z.land(a+65536*x)(c+65536*y)=Z.land a c+65536*Z.land x y.
Proof. apply(land_lane 16);lia. Qed.
Lemma land_mask a k : 0<=k -> 0<=a<2^k -> Z.land a(2^k-1)=a.
Proof. intros K A;replace(2^k-1)with(Z.pred(2^k))by lia;rewrite <-Z.ones_equiv,Z.land_ones by exact K;apply Z.mod_small;exact A. Qed.
Theorem mul_extract product low rest high k : 0<=k ->
 product=low+2^k*rest+2^64*high -> 0<=low<2^k -> 0<=low+2^k*rest<2^64 ->
 Z.shiftr(product mod 2^64)k=rest.
Proof.
 intros K Product Low Bound;rewrite Product,Z.shiftr_div_pow2 by exact K.
 rewrite (Z.mul_comm (2^64) high),Z.add_mod,Z.mod_mul by(discriminate);rewrite Z.add_0_r,Z.mod_mod by(discriminate).
 rewrite Z.mod_small by exact Bound.
 replace(low+2^k*rest)with(rest*2^k+low)by ring.
 rewrite Z.div_add_l by(apply Z.pow_nonzero;lia);rewrite Z.div_small by exact Low;ring.
Qed.
Print Assumptions land_lane.
Print Assumptions mul_extract.
End AguaLFrontDecimalLanes.
