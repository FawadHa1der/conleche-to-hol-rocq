(** Exact packed eight-digit arithmetic of pinned Front/ReadNatSwar.lean.
    Every multiply wraps at 64 bits before the actual shift and mask. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaLFrontDecimalLanes.
Import AguaLFrontDecimalLanes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalSwar.
Definition packed8 x0 x1 x2 x3 x4 x5 x6 x7:=
 x0+256*(x1+256*(x2+256*(x3+256*(x4+256*(x5+256*(x6+256*x7)))))).
Definition swar8Z x:=
 let a:=Z.land(Z.shiftr((x*2561)mod 2^64)8)71777214294589695 in
 let b:=Z.land(Z.shiftr((a*6553601)mod 2^64)16)281470681808895 in
 Z.shiftr((b*42949672960001)mod 2^64)32.
Theorem packed8_and a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 :
 0<=a0<256 -> 0<=a1<256 -> 0<=a2<256 -> 0<=a3<256 ->
 0<=a4<256 -> 0<=a5<256 -> 0<=a6<256 ->
 0<=c0<256 -> 0<=c1<256 -> 0<=c2<256 -> 0<=c3<256 ->
 0<=c4<256 -> 0<=c5<256 -> 0<=c6<256 ->
 Z.land(packed8 a0 a1 a2 a3 a4 a5 a6 a7)(packed8 c0 c1 c2 c3 c4 c5 c6 c7)=
 packed8(Z.land a0 c0)(Z.land a1 c1)(Z.land a2 c2)(Z.land a3 c3)
 (Z.land a4 c4)(Z.land a5 c5)(Z.land a6 c6)(Z.land a7 c7).
Proof. intros;unfold packed8;repeat rewrite land_byte by lia;reflexivity. Qed.
Lemma packed8_alternate a0 a1 a2 a3 a4 a5 a6 :
 0<=a0<256 -> 0<=a1<256 -> 0<=a2<256 -> 0<=a3<256 ->
 0<=a4<256 -> 0<=a5<256 -> 0<=a6<256 ->
 Z.land(packed8 a0 a1 a2 a3 a4 a5 a6 0)71777214294589695=packed8 a0 0 a2 0 a4 0 a6 0.
Proof.
 intros;change 71777214294589695 with(packed8 255 0 255 0 255 0 255 0).
 rewrite packed8_and by lia;rewrite !Z.land_0_r.
 repeat rewrite (land_mask _ 8)by lia;reflexivity.
Qed.
Theorem swar8_digits x0 x1 x2 x3 x4 x5 x6 x7 :
 0<=x0<=9 -> 0<=x1<=9 -> 0<=x2<=9 -> 0<=x3<=9 ->
 0<=x4<=9 -> 0<=x5<=9 -> 0<=x6<=9 -> 0<=x7<=9 ->
 swar8Z(packed8 x0 x1 x2 x3 x4 x5 x6 x7)=
 x0*10000000+x1*1000000+x2*100000+x3*10000+x4*1000+x5*100+x6*10+x7.
Proof.
 intros D0 D1 D2 D3 D4 D5 D6 D7;unfold swar8Z.
 rewrite(mul_extract _ x0
  (packed8(10*x0+x1)(10*x1+x2)(10*x2+x3)(10*x3+x4)(10*x4+x5)(10*x5+x6)(10*x6+x7)0)
  (10*x7)8);try(unfold packed8;lia).
 rewrite packed8_alternate by lia.
 set(a:=10*x0+x1);set(b:=10*x2+x3);set(c:=10*x4+x5);set(d:=10*x6+x7).
 assert(A:0<=a<=99)by(unfold a;lia);assert(B:0<=b<=99)by(unfold b;lia).
 assert(C:0<=c<=99)by(unfold c;lia);assert(D:0<=d<=99)by(unfold d;lia).
 rewrite(mul_extract _ a
  ((100*a+b)+65536*((100*b+c)+65536*((100*c+d)+65536*0)))
  (100*d)16);try(unfold packed8;lia).
 change 281470681808895 with(65535+65536*(0+65536*(65535+65536*0))).
 repeat rewrite land_half by lia;rewrite !Z.land_0_r.
 repeat rewrite(land_mask _ 16)by lia.
 rewrite(mul_extract _ (100*a+b)(10000*(100*a+b)+(100*c+d))(10000*(100*c+d))32);try lia.
Qed.
Print Assumptions swar8_digits.
End AguaLFrontDecimalSwar.
