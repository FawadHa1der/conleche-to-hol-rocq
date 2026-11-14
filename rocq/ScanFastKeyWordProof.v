(** Bounded USize arithmetic refinement for the direct fast classifier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanFastKey ScanFastKeyWord ScanFastKeyProof ScanFastKeyCorrespondence.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanFastKeyWordProof.
Lemma lit1_no_wrap:forall width b i c0,i+1<=width->
 ScanFastKeyWord.lit1 width b i c0=ScanFastKey.lit1 b i c0.
Proof. intros;unfold ScanFastKeyWord.lit1,ScanFastKey.lit1,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit2_no_wrap:forall width b i c0 c1,i+2<=width->
 ScanFastKeyWord.lit2 width b i c0 c1=ScanFastKey.lit2 b i c0 c1.
Proof. intros;unfold ScanFastKeyWord.lit2,ScanFastKey.lit2,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit3_no_wrap:forall width b i c0 c1 c2,i+3<=width->
 ScanFastKeyWord.lit3 width b i c0 c1 c2=ScanFastKey.lit3 b i c0 c1 c2.
Proof. intros;unfold ScanFastKeyWord.lit3,ScanFastKey.lit3,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit4_no_wrap:forall width b i c0 c1 c2 c3,i+4<=width->
 ScanFastKeyWord.lit4 width b i c0 c1 c2 c3=ScanFastKey.lit4 b i c0 c1 c2 c3.
Proof. intros;unfold ScanFastKeyWord.lit4,ScanFastKey.lit4,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit5_no_wrap:forall width b i c0 c1 c2 c3 c4,i+5<=width->
 ScanFastKeyWord.lit5 width b i c0 c1 c2 c3 c4=ScanFastKey.lit5 b i c0 c1 c2 c3 c4.
Proof. intros;unfold ScanFastKeyWord.lit5,ScanFastKey.lit5,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit6_no_wrap:forall width b i c0 c1 c2 c3 c4 c5,i+6<=width->
 ScanFastKeyWord.lit6 width b i c0 c1 c2 c3 c4 c5=ScanFastKey.lit6 b i c0 c1 c2 c3 c4 c5.
Proof. intros;unfold ScanFastKeyWord.lit6,ScanFastKey.lit6,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit7_no_wrap:forall width b i c0 c1 c2 c3 c4 c5 c6,i+7<=width->
 ScanFastKeyWord.lit7 width b i c0 c1 c2 c3 c4 c5 c6=ScanFastKey.lit7 b i c0 c1 c2 c3 c4 c5 c6.
Proof. intros;unfold ScanFastKeyWord.lit7,ScanFastKey.lit7,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit8_no_wrap:forall width b i c0 c1 c2 c3 c4 c5 c6 c7,i+8<=width->
 ScanFastKeyWord.lit8 width b i c0 c1 c2 c3 c4 c5 c6 c7=ScanFastKey.lit8 b i c0 c1 c2 c3 c4 c5 c6 c7.
Proof. intros;unfold ScanFastKeyWord.lit8,ScanFastKey.lit8,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit9_no_wrap:forall width b i c0 c1 c2 c3 c4 c5 c6 c7 c8,i+9<=width->
 ScanFastKeyWord.lit9 width b i c0 c1 c2 c3 c4 c5 c6 c7 c8=ScanFastKey.lit9 b i c0 c1 c2 c3 c4 c5 c6 c7 c8.
Proof. intros;unfold ScanFastKeyWord.lit9,ScanFastKey.lit9,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Lemma lit10_no_wrap:forall width b i c0 c1 c2 c3 c4 c5 c6 c7 c8 c9,i+10<=width->
 ScanFastKeyWord.lit10 width b i c0 c1 c2 c3 c4 c5 c6 c7 c8 c9=ScanFastKey.lit10 b i c0 c1 c2 c3 c4 c5 c6 c7 c8 c9.
Proof. intros;unfold ScanFastKeyWord.lit10,ScanFastKey.lit10,ScanFastKeyWord.add;repeat rewrite Nat.mod_small by lia;reflexivity. Time Qed.
Ltac literal_agreement :=
 repeat first[rewrite lit1_no_wrap by lia|rewrite lit2_no_wrap by lia|rewrite lit3_no_wrap by lia|rewrite lit4_no_wrap by lia|rewrite lit5_no_wrap by lia|rewrite lit6_no_wrap by lia|rewrite lit7_no_wrap by lia|rewrite lit8_no_wrap by lia|rewrite lit9_no_wrap by lia|rewrite lit10_no_wrap by lia];reflexivity.
Ltac key_steps width b i kl head_value :=
 unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;
 assert(step1:ScanFastKeyWord.add width i 1=i+1)by(unfold ScanFastKeyWord.add;apply Nat.mod_small;lia);
 rewrite step1;
 assert(step2:ScanFastKeyWord.add width(i+1)1=i+1+1)by(unfold ScanFastKeyWord.add;apply Nat.mod_small;lia);
 rewrite step2,head_value;cbn beta iota zeta;
 repeat match goal with |-context[if Nat.eqb kl ?n then _ else _]=>
   destruct(Nat.eqb kl n)eqn:? end;
 repeat match goal with h:Nat.eqb _ _=true|-_=>apply Nat.eqb_eq in h end;
 literal_agreement.
Lemma keyAt_97:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=97->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_98:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=98->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_99:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=99->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_100:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=100->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_102:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=102->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_104:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=104->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_105:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=105->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_107:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=107->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_108:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=108->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_109:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=109->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_110:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=110->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_111:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=111->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_112:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=112->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_113:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=113->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_114:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=114->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_115:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=115->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_116:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=116->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_117:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=117->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Lemma keyAt_118:forall width b i kl,i+1+kl<length b->length b<width->
 ScanCursor.byteAt b(i+1)=118->ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof. intros width b i kl bounds size head_value;key_steps width b i kl head_value. Time Qed.
Theorem natural_refinement:forall width b i kl,i+1+kl<length b->length b<width->
 ScanFastKeyWord.keyAt width b i kl=ScanFastKey.keyAt b i kl.
Proof.
 intros width b i kl bounds size;
 assert(step1:ScanFastKeyWord.add width i 1=i+1)by(unfold ScanFastKeyWord.add;apply Nat.mod_small;lia);
 remember(ScanCursor.byteAt b(i+1))as head eqn:head_value;
 symmetry in head_value.
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_97;assumption|].
 destruct head as[|head];[apply keyAt_98;assumption|].
 destruct head as[|head];[apply keyAt_99;assumption|].
 destruct head as[|head];[apply keyAt_100;assumption|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_102;assumption|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_104;assumption|].
 destruct head as[|head];[apply keyAt_105;assumption|].
 destruct head as[|head];[unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_107;assumption|].
 destruct head as[|head];[apply keyAt_108;assumption|].
 destruct head as[|head];[apply keyAt_109;assumption|].
 destruct head as[|head];[apply keyAt_110;assumption|].
 destruct head as[|head];[apply keyAt_111;assumption|].
 destruct head as[|head];[apply keyAt_112;assumption|].
 destruct head as[|head];[apply keyAt_113;assumption|].
 destruct head as[|head];[apply keyAt_114;assumption|].
 destruct head as[|head];[apply keyAt_115;assumption|].
 destruct head as[|head];[apply keyAt_116;assumption|].
 destruct head as[|head];[apply keyAt_117;assumption|].
 destruct head as[|head];[apply keyAt_118;assumption|].
 unfold ScanFastKeyWord.keyAt,ScanFastKey.keyAt;rewrite step1,head_value;reflexivity.
Time Qed.
Theorem keyAt_refines:forall width b i kl,i+1+kl<length b->length b<width->
 ScanFastKeyWord.keyAt width b i kl=Scan.keyOf(ScanFastKeyProof.slice b i kl).
Proof.
 intros;rewrite natural_refinement by assumption;apply ScanFastKeyCorrespondence.keyAt_refines;lia.
Time Qed.
Theorem unknown_iff:forall width b i kl,i+1+kl<length b->length b<width->
 (ScanFastKeyWord.keyAt width b i kl=kUnknown<->
 Scan.keyOf(ScanFastKeyProof.slice b i kl)=kUnknown).
Proof. intros;rewrite keyAt_refines by assumption;reflexivity. Time Qed.
End ScanFastKeyWordProof.
Print Assumptions ScanFastKeyWordProof.natural_refinement.
Print Assumptions ScanFastKeyWordProof.keyAt_refines.
