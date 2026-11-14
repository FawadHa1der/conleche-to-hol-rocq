(** Encoding a Unicode scalar is one complete UTF8 decoder step, with
    arbitrary following bytes retained exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8Encode ScanUtf8Prefix ScanUtf8List.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanUtf8Roundtrip.
Definition Scalar n:=(Z.of_nat n<1114112 /\ (Z.of_nat n<55296 \/ 57343<Z.of_nat n))%Z.
Lemma scalar_bool n:ScanUtf8Encode.scalar n=true<->Scalar n.
Proof.
 unfold ScanUtf8Encode.scalar,Scalar;rewrite orb_true_iff,andb_true_iff,!Z.ltb_lt;lia.
Qed.
Lemma digits64 n:
 n=64*(n/64)+n mod 64 /\
 n/64=64*(n/4096)+(n/64)mod 64 /\
 n/4096=64*(n/262144)+(n/4096)mod 64 /\
 n mod 64<64 /\ (n/64)mod 64<64 /\ (n/4096)mod 64<64.
Proof.
 pose proof(Nat.div_mod n 64 ltac:(lia))as A.
 pose proof(Nat.div_mod(n/64)64 ltac:(lia))as B.
 pose proof(Nat.div_mod(n/4096)64 ltac:(lia))as C.
 rewrite Nat.div_div in B,C by lia.
 change(n/64=64*(n/4096)+(n/64)mod 64)in B.
 change(n/4096=64*(n/262144)+(n/4096)mod 64)in C.
 pose proof(Nat.mod_upper_bound n 64 ltac:(lia)).
 pose proof(Nat.mod_upper_bound(n/64)64 ltac:(lia)).
 pose proof(Nat.mod_upper_bound(n/4096)64 ltac:(lia));lia.
Qed.
Lemma cont64 n:Scan.cont(128+n mod 64)=true.
Proof. unfold Scan.cont;apply ScanUtf8List.range_true;pose proof(Nat.mod_upper_bound n 64 ltac:(lia));lia. Qed.
Theorem scalar_append n tail:Scalar n->
 Scan.decodeUTF8(Scan.utf8Of n++tail)=option_map(cons n)(Scan.decodeUTF8 tail).
Proof.
 intros[Bound Valid];pose proof(digits64 n)as[D0[D1[D2[M0[M1 M2]]]]].
 unfold Scan.utf8Of;destruct(n<?128)eqn:A;
   [apply Nat.ltb_lt in A|apply Nat.ltb_ge in A].
 - cbn[app Scan.decodeUTF8];assert(E:(n<?128)=true)by(apply Nat.ltb_lt;assumption).
   rewrite E;reflexivity.
 - destruct(n<?2048)eqn:B;[apply Nat.ltb_lt in B|apply Nat.ltb_ge in B].
   + cbn[app];rewrite ScanUtf8Prefix.two by(try apply cont64;lia).
     replace((192+n/64-192)*64+(128+n mod 64)-128)with n by lia;reflexivity.
   + destruct(n<?65536)eqn:C;[apply Nat.ltb_lt in C|apply Nat.ltb_ge in C].
     * apply Nat2Z.inj_lt in C;change(Z.of_nat n<65536)%Z in C.
       cbn[app];rewrite ScanUtf8Prefix.three.
       -- replace((224+n/4096-224)*4096+(128+(n/64)mod 64-128)*64+(128+n mod 64)-128)with n by lia;reflexivity.
       -- lia.
       -- destruct(224+n/4096=?224)eqn:E;[apply Nat.eqb_eq in E|apply Nat.eqb_neq in E].
          ++ apply ScanUtf8List.range_true;lia.
          ++ destruct(224+n/4096=?237)eqn:F;[apply Nat.eqb_eq in F|apply Nat.eqb_neq in F].
             ** apply ScanUtf8List.range_true;lia.
             ** apply cont64.
       -- apply cont64.
     * apply Nat2Z.inj_le in C;change(65536<=Z.of_nat n)%Z in C.
       cbn[app];rewrite ScanUtf8Prefix.four.
       -- assert(Value:(240+n/262144-240)*(64*4096)+(128+(n/4096)mod 64-128)*4096+
         (128+(n/64)mod 64-128)*64+(128+n mod 64)-128=n)by lia.
          change(option_map(cons((240+n/262144-240)*(64*4096)+(128+(n/4096)mod 64-128)*4096+
            (128+(n/64)mod 64-128)*64+(128+n mod 64)-128))(Scan.decodeUTF8 tail)=option_map(cons n)(Scan.decodeUTF8 tail)).
          rewrite Value;reflexivity.
       -- lia.
       -- destruct(240+n/262144=?240)eqn:E;[apply Nat.eqb_eq in E|apply Nat.eqb_neq in E].
          ++ apply ScanUtf8List.range_true;lia.
          ++ destruct(240+n/262144=?244)eqn:F;[apply Nat.eqb_eq in F|apply Nat.eqb_neq in F].
             ** apply ScanUtf8List.range_true;lia.
             ** apply cont64.
       -- apply cont64.
       -- apply cont64.
Qed.
Theorem encode_append n tail:Scalar n->
 Scan.decodeUTF8(ScanUtf8Encode.encode n++tail)=option_map(cons n)(Scan.decodeUTF8 tail).
Proof. intro S;rewrite ScanUtf8Encode.encode_source by(unfold Scalar in S;lia);apply scalar_append;assumption. Qed.
Theorem list_roundtrip cs:Forall Scalar cs->Scan.decodeUTF8(ScanUtf8Encode.encodeList cs)=Some cs.
Proof.
 intro Valid;induction Valid as[|c cs Head Tail IH];[reflexivity|].
 change(Scan.decodeUTF8(ScanUtf8Encode.encode c++ScanUtf8Encode.encodeList cs)=Some(c::cs)).
 rewrite encode_append by assumption;rewrite IH;reflexivity.
Qed.
End ScanUtf8Roundtrip.
Print Assumptions ScanUtf8Roundtrip.scalar_append.
Print Assumptions ScanUtf8Roundtrip.list_roundtrip.
