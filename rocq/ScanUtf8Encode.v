(** Char.ofNat and String.utf8EncodeChar from both pinned Preludes.
    UInt8.ofNat is explicit modulo 256, including every leading byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanFastEscapeOne ScanFastEscapeRange ScanFastEscapeScalarValid.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanUtf8Encode.
Definition scalar n := (Z.of_nat n <? 55296)%Z ||
  ((57343 <? Z.of_nat n)%Z && (Z.of_nat n <? 1114112)%Z).
Definition charOfNat n := if scalar n then n else 0.
Definition encode n : list nat :=
  if (Z.of_nat n<=?127)%Z then [n mod 256] else
  if (Z.of_nat n<=?2047)%Z then [(n/64 mod 32+192)mod 256;(n mod 64+128)mod 256] else
  if (Z.of_nat n<=?65535)%Z then
    [(n/4096 mod 16+224)mod 256;(n/64 mod 64+128)mod 256;(n mod 64+128)mod 256] else
    [(n/262144 mod 8+240)mod 256;(n/4096 mod 64+128)mod 256;
     (n/64 mod 64+128)mod 256;(n mod 64+128)mod 256].
Definition encodeList := flat_map encode.
Definition push bytes cp := bytes++encodeList[cp].
Definition singleton cp := push [] cp.
Lemma singleton_encode cp : singleton cp=encode cp.
Proof. unfold singleton,push,encodeList;cbn [flat_map app];apply app_nil_r. Qed.
Theorem bytes n : Forall(fun b=>b<256)(encode n).
Proof.
  unfold encode;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;
    repeat(apply Forall_cons;[apply Nat.mod_upper_bound;lia|]);apply Forall_nil.
Qed.
Lemma threshold n k : (Z.of_nat n<=?k)%Z=(Z.of_nat n<?k+1)%Z.
Proof.
  destruct(Z.of_nat n<=?k)%Z eqn:A,(Z.of_nat n<?k+1)%Z eqn:B;try reflexivity;
    try apply Z.leb_le in A;try apply Z.leb_gt in A;try apply Z.ltb_lt in B;try apply Z.ltb_ge in B;lia.
Qed.
Theorem encode_source n : (Z.of_nat n<1114112)%Z -> encode n=Scan.utf8Of n.
Proof.
  intro Bound;unfold encode,Scan.utf8Of.
  rewrite !threshold,!ScanFastEscapeOne.nat_lt_z.
  change((if (Z.of_nat n<?128)%Z then [n mod 256] else
    if (Z.of_nat n<?2048)%Z then [(n/64 mod 32+192)mod 256;(n mod 64+128)mod 256] else
    if (Z.of_nat n<?65536)%Z then
      [(n/4096 mod 16+224)mod 256;(n/64 mod 64+128)mod 256;(n mod 64+128)mod 256] else
      [(n/262144 mod 8+240)mod 256;(n/4096 mod 64+128)mod 256;(n/64 mod 64+128)mod 256;(n mod 64+128)mod 256])=
    (if (Z.of_nat n<?128)%Z then [n] else
     if (Z.of_nat n<?2048)%Z then [192+n/64;128+n mod 64] else
     if (Z.of_nat n<?65536)%Z then [224+n/4096;128+(n/64)mod 64;128+n mod 64] else
       [240+n/262144;128+(n/4096)mod 64;128+(n/64)mod 64;128+n mod 64])).
  pose proof(Nat.mod_upper_bound n 64 ltac:(lia))as M0.
  pose proof(Nat.mod_upper_bound(n/64)64 ltac:(lia))as M1.
  pose proof(Nat.mod_upper_bound(n/4096)64 ltac:(lia))as M2.
  destruct(Z.of_nat n<?128)%Z eqn:A.
  - apply Z.ltb_lt in A;rewrite Nat.mod_small by lia;reflexivity.
  - destruct(Z.of_nat n<?2048)%Z eqn:B.
    + apply Z.ltb_lt in B.
      assert(D:n/64<32)by(apply Nat.div_lt_upper_bound;lia).
      rewrite(Nat.mod_small(n/64)32)by lia.
      rewrite(Nat.mod_small(n/64+192)256),(Nat.mod_small(n mod 64+128)256)by lia.
      rewrite(Nat.add_comm(n/64)192),(Nat.add_comm(n mod 64)128);reflexivity.
    + destruct(Z.of_nat n<?65536)%Z eqn:C.
      * apply Z.ltb_lt in C.
        assert(D:n/4096<16)by(apply Nat.div_lt_upper_bound;lia).
        rewrite(Nat.mod_small(n/4096)16)by lia.
        rewrite(Nat.mod_small(n/4096+224)256),(Nat.mod_small(n/64 mod 64+128)256),
          (Nat.mod_small(n mod 64+128)256)by lia.
        rewrite(Nat.add_comm(n/4096)224),(Nat.add_comm(n/64 mod 64)128),(Nat.add_comm(n mod 64)128);reflexivity.
      * assert(D:n/262144<8).
        {change(n/(64*4096)<8);apply Nat.div_lt_upper_bound;lia. }
        rewrite(Nat.mod_small(n/262144)8)by lia.
        rewrite(Nat.mod_small(n/262144+240)256),(Nat.mod_small(n/4096 mod 64+128)256),
          (Nat.mod_small(n/64 mod 64+128)256),(Nat.mod_small(n mod 64+128)256)by lia.
        rewrite(Nat.add_comm(n/262144)240),(Nat.add_comm(n/4096 mod 64)128),
          (Nat.add_comm(n/64 mod 64)128),(Nat.add_comm(n mod 64)128);reflexivity.
Qed.
Theorem escape_char b j cp next : ScanFastEscapeOne.escape b j=Some(cp,next) ->
  charOfNat(Z.to_nat cp)=Z.to_nat cp.
Proof.
  intro E;pose proof(ScanFastEscapeRange.success b j cp next E)as Range.
  pose proof(ScanFastEscapeScalarValid.success b j cp next E)as Valid.
  unfold charOfNat,scalar;rewrite Z2Nat.id by lia.
  assert(V:((cp<?55296)%Z || ((57343<?cp)%Z && (cp<?1114112)%Z))=true).
  {apply orb_true_iff;destruct Valid as[V|V].
   - left;apply Z.ltb_lt;lia.
   - right;apply andb_true_iff;split;apply Z.ltb_lt;lia. }
  rewrite V;reflexivity.
Qed.
End ScanUtf8Encode.
Print Assumptions ScanUtf8Encode.encode_source.
Print Assumptions ScanUtf8Encode.escape_char.
