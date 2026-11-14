(** Decoder equations for one explicitly guarded UTF8 character. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8List.
Import ListNotations.
Unset Implicit Arguments.
Module ScanUtf8Prefix.
Lemma two a b tail:194<=a<=223->Scan.cont b=true->
 Scan.decodeUTF8(a::b::tail)=option_map(cons((a-192)*64+b-128))(Scan.decodeUTF8 tail).
Proof.
 intros A B;cbn[Scan.decodeUTF8].
 assert(E:(a<?128)=false)by(apply Nat.ltb_ge;lia);rewrite E.
 rewrite ScanUtf8List.range_true by lia;rewrite B;reflexivity.
Qed.
Lemma three a b c tail:224<=a<=239->
 (if a=?224 then Scan.inRange 160 191 b else if a=?237 then Scan.inRange 128 159 b else Scan.cont b)=true->Scan.cont c=true->
 Scan.decodeUTF8(a::b::c::tail)=option_map(cons((a-224)*4096+(b-128)*64+c-128))(Scan.decodeUTF8 tail).
Proof.
 intros A B C;cbn[Scan.decodeUTF8].
 assert(E:(a<?128)=false)by(apply Nat.ltb_ge;lia);rewrite E.
 rewrite ScanUtf8List.range_false by lia;rewrite ScanUtf8List.range_true by lia.
 rewrite B,C;reflexivity.
Qed.
Lemma four a b c d tail:240<=a<=244->
 (if a=?240 then Scan.inRange 144 191 b else if a=?244 then Scan.inRange 128 143 b else Scan.cont b)=true->
 Scan.cont c=true->Scan.cont d=true->
 Scan.decodeUTF8(a::b::c::d::tail)=option_map(cons((a-240)*262144+(b-128)*4096+(c-128)*64+d-128))(Scan.decodeUTF8 tail).
Proof.
 intros A B C D;cbn[Scan.decodeUTF8].
 assert(E:(a<?128)=false)by(apply Nat.ltb_ge;lia);rewrite E.
 rewrite(ScanUtf8List.range_false 194 223 a),(ScanUtf8List.range_false 224 239 a)by lia.
 rewrite ScanUtf8List.range_true by lia;rewrite B,C,D;reflexivity.
Qed.
End ScanUtf8Prefix.
Print Assumptions ScanUtf8Prefix.four.
