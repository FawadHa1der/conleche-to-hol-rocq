(** The direct key switch agrees with the complete list lookup, including
    unknown keys. All quantified input bytes and offsets are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanFastKey ScanFastKeyProof.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanFastKeyCorrespondence.
Lemma literal_kAll:forall b i,ScanFastKeyProof.slice b i 3=[97;108;108]->
 ScanFastKey.keyAt b i 3=kAll.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=97).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=108).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=108).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kApp:forall b i,ScanFastKeyProof.slice b i 3=[97;112;112]->
 ScanFastKey.keyAt b i 3=kApp.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=97).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=112).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=112).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kArg:forall b i,ScanFastKeyProof.slice b i 3=[97;114;103]->
 ScanFastKey.keyAt b i 3=kArg.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=97).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=114).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=103).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kAxiom:forall b i,ScanFastKeyProof.slice b i 5=[97;120;105;111;109]->
 ScanFastKey.keyAt b i 5=kAxiom.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=97).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=120).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=105).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=111).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=109).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kBinderInfo:forall b i,ScanFastKeyProof.slice b i 10=[98;105;110;100;101;114;73;110;102;111]->
 ScanFastKey.keyAt b i 10=kBinderInfo.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=98).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=105).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=110).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=100).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=101).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=114).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=73).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=110).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=102).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 8 ltac:(lia)),equal;reflexivity. }
 assert(r9:ScanCursor.byteAt b(i+1+1+8)=111).
 {replace(i+1+1+8)with(i+1+9)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 9 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?r9;reflexivity.
Qed.
Lemma literal_kBody:forall b i,ScanFastKeyProof.slice b i 4=[98;111;100;121]->
 ScanFastKey.keyAt b i 4=kBody.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=98).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=111).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=100).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=121).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kBvar:forall b i,ScanFastKeyProof.slice b i 4=[98;118;97;114]->
 ScanFastKey.keyAt b i 4=kBvar.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=98).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=118).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=97).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=114).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kCidx:forall b i,ScanFastKeyProof.slice b i 4=[99;105;100;120]->
 ScanFastKey.keyAt b i 4=kCidx.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=99).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=105).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=100).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=120).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kConst:forall b i,ScanFastKeyProof.slice b i 5=[99;111;110;115;116]->
 ScanFastKey.keyAt b i 5=kConst.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=99).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=111).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=110).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=115).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=116).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kCtor:forall b i,ScanFastKeyProof.slice b i 4=[99;116;111;114]->
 ScanFastKey.keyAt b i 4=kCtor.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=99).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=116).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=111).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=114).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kCtors:forall b i,ScanFastKeyProof.slice b i 5=[99;116;111;114;115]->
 ScanFastKey.keyAt b i 5=kCtors.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=99).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=116).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=111).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=114).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=115).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kDef:forall b i,ScanFastKeyProof.slice b i 3=[100;101;102]->
 ScanFastKey.keyAt b i 3=kDef.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=100).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=101).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=102).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kFn:forall b i,ScanFastKeyProof.slice b i 2=[102;110]->
 ScanFastKey.keyAt b i 2=kFn.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=102).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=110).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 1 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1;reflexivity.
Qed.
Lemma literal_kForallE:forall b i,ScanFastKeyProof.slice b i 7=[102;111;114;97;108;108;69]->
 ScanFastKey.keyAt b i 7=kForallE.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=102).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=111).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=114).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=97).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=108).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=108).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=69).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 6 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6;reflexivity.
Qed.
Lemma literal_kHints:forall b i,ScanFastKeyProof.slice b i 5=[104;105;110;116;115]->
 ScanFastKey.keyAt b i 5=kHints.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=104).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=105).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=110).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=116).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=115).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kI:forall b i,ScanFastKeyProof.slice b i 1=[105]->
 ScanFastKey.keyAt b i 1=kI.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 1 0 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0;reflexivity.
Qed.
Lemma literal_kIdx:forall b i,ScanFastKeyProof.slice b i 3=[105;100;120]->
 ScanFastKey.keyAt b i 3=kIdx.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=100).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=120).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kIe:forall b i,ScanFastKeyProof.slice b i 2=[105;101]->
 ScanFastKey.keyAt b i 2=kIe.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=101).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 1 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1;reflexivity.
Qed.
Lemma literal_kIl:forall b i,ScanFastKeyProof.slice b i 2=[105;108]->
 ScanFastKey.keyAt b i 2=kIl.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=108).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 1 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1;reflexivity.
Qed.
Lemma literal_kImax:forall b i,ScanFastKeyProof.slice b i 4=[105;109;97;120]->
 ScanFastKey.keyAt b i 4=kImax.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=109).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=97).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=120).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kIn:forall b i,ScanFastKeyProof.slice b i 2=[105;110]->
 ScanFastKey.keyAt b i 2=kIn.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=110).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 1 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1;reflexivity.
Qed.
Lemma literal_kInduct:forall b i,ScanFastKeyProof.slice b i 6=[105;110;100;117;99;116]->
 ScanFastKey.keyAt b i 6=kInduct.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=110).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=100).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=117).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=99).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=116).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 5 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5;reflexivity.
Qed.
Lemma literal_kInductive:forall b i,ScanFastKeyProof.slice b i 9=[105;110;100;117;99;116;105;118;101]->
 ScanFastKey.keyAt b i 9=kInductive.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=110).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=100).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=117).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=99).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=116).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=105).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=118).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=101).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 8 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8;reflexivity.
Qed.
Lemma literal_kIsRec:forall b i,ScanFastKeyProof.slice b i 5=[105;115;82;101;99]->
 ScanFastKey.keyAt b i 5=kIsRec.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=115).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=82).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=99).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kIsReflexive:forall b i,ScanFastKeyProof.slice b i 11=[105;115;82;101;102;108;101;120;105;118;101]->
 ScanFastKey.keyAt b i 11=kIsReflexive.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=115).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=82).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=102).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=108).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=101).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=120).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=105).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 8 ltac:(lia)),equal;reflexivity. }
 assert(r9:ScanCursor.byteAt b(i+1+1+8)=118).
 {replace(i+1+1+8)with(i+1+9)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 9 ltac:(lia)),equal;reflexivity. }
 assert(r10:ScanCursor.byteAt b(i+1+1+9)=101).
 {replace(i+1+1+9)with(i+1+10)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 10 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?r9,?r10;reflexivity.
Qed.
Lemma literal_kIsUnsafe:forall b i,ScanFastKeyProof.slice b i 8=[105;115;85;110;115;97;102;101]->
 ScanFastKey.keyAt b i 8=kIsUnsafe.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=105).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=115).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=85).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=110).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=115).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=97).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=102).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=101).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 7 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7;reflexivity.
Qed.
Lemma literal_kK:forall b i,ScanFastKeyProof.slice b i 1=[107]->
 ScanFastKey.keyAt b i 1=kK.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=107).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 1 0 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0;reflexivity.
Qed.
Lemma literal_kKind:forall b i,ScanFastKeyProof.slice b i 4=[107;105;110;100]->
 ScanFastKey.keyAt b i 4=kKind.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=107).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=105).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=110).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=100).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kLam:forall b i,ScanFastKeyProof.slice b i 3=[108;97;109]->
 ScanFastKey.keyAt b i 3=kLam.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=108).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=97).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kLetE:forall b i,ScanFastKeyProof.slice b i 4=[108;101;116;69]->
 ScanFastKey.keyAt b i 4=kLetE.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=108).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=101).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=116).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=69).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kLevelParams:forall b i,ScanFastKeyProof.slice b i 11=[108;101;118;101;108;80;97;114;97;109;115]->
 ScanFastKey.keyAt b i 11=kLevelParams.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=108).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=101).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=118).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=108).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=80).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=97).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=114).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=97).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 8 ltac:(lia)),equal;reflexivity. }
 assert(r9:ScanCursor.byteAt b(i+1+1+8)=109).
 {replace(i+1+1+8)with(i+1+9)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 9 ltac:(lia)),equal;reflexivity. }
 assert(r10:ScanCursor.byteAt b(i+1+1+9)=115).
 {replace(i+1+1+9)with(i+1+10)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 11 10 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?r9,?r10;reflexivity.
Qed.
Lemma literal_kMax:forall b i,ScanFastKeyProof.slice b i 3=[109;97;120]->
 ScanFastKey.keyAt b i 3=kMax.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=109).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=97).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=120).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kMeta:forall b i,ScanFastKeyProof.slice b i 4=[109;101;116;97]->
 ScanFastKey.keyAt b i 4=kMeta.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=109).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=101).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=116).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=97).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kName:forall b i,ScanFastKeyProof.slice b i 4=[110;97;109;101]->
 ScanFastKey.keyAt b i 4=kName.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=97).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kNatVal:forall b i,ScanFastKeyProof.slice b i 6=[110;97;116;86;97;108]->
 ScanFastKey.keyAt b i 6=kNatVal.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=97).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=116).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=86).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=97).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=108).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 5 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5;reflexivity.
Qed.
Lemma literal_kNfields:forall b i,ScanFastKeyProof.slice b i 7=[110;102;105;101;108;100;115]->
 ScanFastKey.keyAt b i 7=kNfields.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=102).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=105).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=108).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=100).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=115).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 6 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6;reflexivity.
Qed.
Lemma literal_kNondep:forall b i,ScanFastKeyProof.slice b i 6=[110;111;110;100;101;112]->
 ScanFastKey.keyAt b i 6=kNondep.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=111).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=110).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=100).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=101).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=112).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 5 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5;reflexivity.
Qed.
Lemma literal_kNum:forall b i,ScanFastKeyProof.slice b i 3=[110;117;109]->
 ScanFastKey.keyAt b i 3=kNum.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kNumFields:forall b i,ScanFastKeyProof.slice b i 9=[110;117;109;70;105;101;108;100;115]->
 ScanFastKey.keyAt b i 9=kNumFields.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=70).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=105).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=101).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=108).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=100).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=115).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 8 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8;reflexivity.
Qed.
Lemma literal_kNumIndices:forall b i,ScanFastKeyProof.slice b i 10=[110;117;109;73;110;100;105;99;101;115]->
 ScanFastKey.keyAt b i 10=kNumIndices.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=73).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=110).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=100).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=105).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=99).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=101).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 8 ltac:(lia)),equal;reflexivity. }
 assert(r9:ScanCursor.byteAt b(i+1+1+8)=115).
 {replace(i+1+1+8)with(i+1+9)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 9 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?r9;reflexivity.
Qed.
Lemma literal_kNumMinors:forall b i,ScanFastKeyProof.slice b i 9=[110;117;109;77;105;110;111;114;115]->
 ScanFastKey.keyAt b i 9=kNumMinors.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=77).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=105).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=110).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=111).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=114).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=115).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 8 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8;reflexivity.
Qed.
Lemma literal_kNumMotives:forall b i,ScanFastKeyProof.slice b i 10=[110;117;109;77;111;116;105;118;101;115]->
 ScanFastKey.keyAt b i 10=kNumMotives.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=77).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=111).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=116).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=105).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=118).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=101).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 8 ltac:(lia)),equal;reflexivity. }
 assert(r9:ScanCursor.byteAt b(i+1+1+8)=115).
 {replace(i+1+1+8)with(i+1+9)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 10 9 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8,?r9;reflexivity.
Qed.
Lemma literal_kNumNested:forall b i,ScanFastKeyProof.slice b i 9=[110;117;109;78;101;115;116;101;100]->
 ScanFastKey.keyAt b i 9=kNumNested.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=78).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=101).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=115).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=116).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=101).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=100).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 8 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8;reflexivity.
Qed.
Lemma literal_kNumParams:forall b i,ScanFastKeyProof.slice b i 9=[110;117;109;80;97;114;97;109;115]->
 ScanFastKey.keyAt b i 9=kNumParams.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=110).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=80).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=97).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=114).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=97).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=109).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 7 ltac:(lia)),equal;reflexivity. }
 assert(r8:ScanCursor.byteAt b(i+1+1+7)=115).
 {replace(i+1+1+7)with(i+1+8)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 9 8 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7,?r8;reflexivity.
Qed.
Lemma literal_kOpaque:forall b i,ScanFastKeyProof.slice b i 6=[111;112;97;113;117;101]->
 ScanFastKey.keyAt b i 6=kOpaque.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=111).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=112).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=97).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=113).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=117).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=101).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 5 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5;reflexivity.
Qed.
Lemma literal_kParam:forall b i,ScanFastKeyProof.slice b i 5=[112;97;114;97;109]->
 ScanFastKey.keyAt b i 5=kParam.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=112).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=97).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=114).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=97).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=109).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kPre:forall b i,ScanFastKeyProof.slice b i 3=[112;114;101]->
 ScanFastKey.keyAt b i 3=kPre.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=112).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=114).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=101).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kProj:forall b i,ScanFastKeyProof.slice b i 4=[112;114;111;106]->
 ScanFastKey.keyAt b i 4=kProj.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=112).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=114).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=111).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=106).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kQuot:forall b i,ScanFastKeyProof.slice b i 4=[113;117;111;116]->
 ScanFastKey.keyAt b i 4=kQuot.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=113).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=111).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=116).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kRecs:forall b i,ScanFastKeyProof.slice b i 4=[114;101;99;115]->
 ScanFastKey.keyAt b i 4=kRecs.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=114).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=101).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=99).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=115).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kRegular:forall b i,ScanFastKeyProof.slice b i 7=[114;101;103;117;108;97;114]->
 ScanFastKey.keyAt b i 7=kRegular.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=114).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=101).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=103).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=117).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=108).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=97).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=114).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 7 6 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6;reflexivity.
Qed.
Lemma literal_kRhs:forall b i,ScanFastKeyProof.slice b i 3=[114;104;115]->
 ScanFastKey.keyAt b i 3=kRhs.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=114).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=104).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=115).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kRules:forall b i,ScanFastKeyProof.slice b i 5=[114;117;108;101;115]->
 ScanFastKey.keyAt b i 5=kRules.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=114).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=108).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=115).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kSafety:forall b i,ScanFastKeyProof.slice b i 6=[115;97;102;101;116;121]->
 ScanFastKey.keyAt b i 6=kSafety.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=115).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=97).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=102).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=116).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=121).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 5 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5;reflexivity.
Qed.
Lemma literal_kSort:forall b i,ScanFastKeyProof.slice b i 4=[115;111;114;116]->
 ScanFastKey.keyAt b i 4=kSort.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=115).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=111).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=114).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=116).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kStr:forall b i,ScanFastKeyProof.slice b i 3=[115;116;114]->
 ScanFastKey.keyAt b i 3=kStr.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=115).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=116).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=114).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kStrVal:forall b i,ScanFastKeyProof.slice b i 6=[115;116;114;86;97;108]->
 ScanFastKey.keyAt b i 6=kStrVal.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=115).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=116).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=114).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=86).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=97).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=108).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 5 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5;reflexivity.
Qed.
Lemma literal_kStruct:forall b i,ScanFastKeyProof.slice b i 6=[115;116;114;117;99;116]->
 ScanFastKey.keyAt b i 6=kStruct.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=115).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=116).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=114).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=117).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=99).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=116).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 6 5 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5;reflexivity.
Qed.
Lemma literal_kSucc:forall b i,ScanFastKeyProof.slice b i 4=[115;117;99;99]->
 ScanFastKey.keyAt b i 4=kSucc.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=115).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=117).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=99).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=99).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kThm:forall b i,ScanFastKeyProof.slice b i 3=[116;104;109]->
 ScanFastKey.keyAt b i 3=kThm.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=116).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=104).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=109).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 3 2 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2;reflexivity.
Qed.
Lemma literal_kType:forall b i,ScanFastKeyProof.slice b i 4=[116;121;112;101]->
 ScanFastKey.keyAt b i 4=kType.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=116).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=121).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=112).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 4 3 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3;reflexivity.
Qed.
Lemma literal_kTypeName:forall b i,ScanFastKeyProof.slice b i 8=[116;121;112;101;78;97;109;101]->
 ScanFastKey.keyAt b i 8=kTypeName.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=116).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=121).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=112).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=78).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 4 ltac:(lia)),equal;reflexivity. }
 assert(r5:ScanCursor.byteAt b(i+1+1+4)=97).
 {replace(i+1+1+4)with(i+1+5)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 5 ltac:(lia)),equal;reflexivity. }
 assert(r6:ScanCursor.byteAt b(i+1+1+5)=109).
 {replace(i+1+1+5)with(i+1+6)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 6 ltac:(lia)),equal;reflexivity. }
 assert(r7:ScanCursor.byteAt b(i+1+1+6)=101).
 {replace(i+1+1+6)with(i+1+7)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 8 7 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4,?r5,?r6,?r7;reflexivity.
Qed.
Lemma literal_kTypes:forall b i,ScanFastKeyProof.slice b i 5=[116;121;112;101;115]->
 ScanFastKey.keyAt b i 5=kTypes.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=116).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=121).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=112).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=101).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=115).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Lemma literal_kUs:forall b i,ScanFastKeyProof.slice b i 2=[117;115]->
 ScanFastKey.keyAt b i 2=kUs.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=117).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=115).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 2 1 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1;reflexivity.
Qed.
Lemma literal_kValue:forall b i,ScanFastKeyProof.slice b i 5=[118;97;108;117;101]->
 ScanFastKey.keyAt b i 5=kValue.
Proof.
 intros b i equal.
 assert(r0:ScanCursor.byteAt b(i+1)=118).
 {replace(i+1)with(i+1+0)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 0 ltac:(lia)),equal;reflexivity. }
 assert(r1:ScanCursor.byteAt b(i+1+1)=97).
 {replace(i+1+1)with(i+1+1)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 1 ltac:(lia)),equal;reflexivity. }
 assert(r2:ScanCursor.byteAt b(i+1+1+1)=108).
 {replace(i+1+1+1)with(i+1+2)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 2 ltac:(lia)),equal;reflexivity. }
 assert(r3:ScanCursor.byteAt b(i+1+1+2)=117).
 {replace(i+1+1+2)with(i+1+3)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 3 ltac:(lia)),equal;reflexivity. }
 assert(r4:ScanCursor.byteAt b(i+1+1+3)=101).
 {replace(i+1+1+3)with(i+1+4)by lia;rewrite <-(ScanFastKeyProof.slice_nth b i 5 4 ltac:(lia)),equal;reflexivity. }
 unfold ScanFastKey.keyAt;rewrite r0;cbn beta iota zeta;cbn[Nat.eqb].
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,ScanFastKey.lit9,ScanFastKey.lit10.
 rewrite ?r0,?r1,?r2,?r3,?r4;reflexivity.
Qed.
Theorem known_complete:forall spelling k,In(spelling,k)Scan.keyTable->
 forall b i,ScanFastKeyProof.slice b i(length spelling)=spelling->
 ScanFastKey.keyAt b i(length spelling)=k.
Proof.
 intros spelling k member b i equal;unfold Scan.keyTable in member.
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kAll;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kApp;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kArg;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kAxiom;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kBinderInfo;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kBody;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kBvar;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kCidx;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kConst;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kCtor;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kCtors;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kDef;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kFn;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kForallE;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kHints;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kI;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kIdx;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kIe;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kIl;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kImax;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kIn;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kInduct;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kInductive;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kIsRec;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kIsReflexive;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kIsUnsafe;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kK;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kKind;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kLam;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kLetE;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kLevelParams;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kMax;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kMeta;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kName;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNatVal;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNfields;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNondep;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNum;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNumFields;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNumIndices;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNumMinors;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNumMotives;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNumNested;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kNumParams;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kOpaque;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kParam;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kPre;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kProj;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kQuot;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kRecs;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kRegular;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kRhs;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kRules;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kSafety;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kSort;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kStr;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kStrVal;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kStruct;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kSucc;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kThm;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kType;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kTypeName;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kTypes;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kUs;exact equal|].
 destruct member as[entry|member];[injection entry as es ek;subst spelling k;apply literal_kValue;exact equal|].
 contradiction.
Qed.
Lemma bytesEq_equal:forall xs ys,Scan.bytesEq xs ys=true->xs=ys.
Proof.
 induction xs as[|x xs ih];intros[|y ys]test;try discriminate;[reflexivity|].
 cbn[Scan.bytesEq]in test;apply andb_true_iff in test;destruct test as[head tail].
 apply Nat.eqb_eq in head;subst y;f_equal;apply ih;assumption.
Qed.
Lemma lookup_known:forall table key,Scan.keyLookup key table<>kUnknown->
 In(key,Scan.keyLookup key table)table.
Proof.
 induction table as[|[spelling k]table ih];intros key known;[contradiction|].
 cbn[Scan.keyLookup]in *;destruct(Scan.bytesEq key spelling)eqn:test.
 - apply bytesEq_equal in test;subst spelling;left;reflexivity.
 - right;apply ih;assumption.
Qed.
Lemma table_valid:Forall(fun entry=>Scan.keyOf(fst entry)=snd entry)Scan.keyTable.
Proof. vm_compute;repeat constructor. Qed.
Definition key_dec:forall k k':Key,{k=k'}+{k<>k'}.
Proof. decide equality. Defined.
Theorem keyAt_refines:forall b i kl,i+1+kl<=length b->
 ScanFastKey.keyAt b i kl=Scan.keyOf(ScanFastKeyProof.slice b i kl).
Proof.
 intros b i kl bounds;destruct(ScanFastKeyProof.keyAt_sound b i kl bounds)as[unknown|known].
 - destruct(key_dec(Scan.keyOf(ScanFastKeyProof.slice b i kl))kUnknown)as[same|different].
   + congruence.
   + pose proof(lookup_known Scan.keyTable(ScanFastKeyProof.slice b i kl)different)as entry.
     pose proof(known_complete _ _ entry b i)as complete.
     rewrite(ScanFastKeyProof.slice_length b i kl bounds)in complete.
     specialize(complete eq_refl);exact complete.
 - symmetry;pose proof table_valid as valid;rewrite Forall_forall in valid.
   exact(valid _ known).
Qed.
Theorem unknown_iff:forall b i kl,i+1+kl<=length b->
 (ScanFastKey.keyAt b i kl=kUnknown<->Scan.keyOf(ScanFastKeyProof.slice b i kl)=kUnknown).
Proof. intros;rewrite keyAt_refines by assumption;reflexivity. Qed.
End ScanFastKeyCorrespondence.
Print Assumptions ScanFastKeyCorrespondence.known_complete.
Print Assumptions ScanFastKeyCorrespondence.keyAt_refines.
Print Assumptions ScanFastKeyCorrespondence.unknown_iff.
