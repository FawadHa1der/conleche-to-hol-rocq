(** The actual decoder's scalar range and assembly checks are the pinned
    library's checked UTF8 scalar operations, including invalid leaders. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLFrontUtf8CharScalar Scan ScanUtf8ByteClass
  ScanUtf8Assembly ScanUtf8Checked ScanUtf8CheckedRange.
Import AguaLFrontUtf8CharScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8CharChecked.
Lemma bad_continuation_source c : (c<256)%nat ->
  badContinuation(Z.of_nat c)=ScanUtf8ByteClass.invalidContinuation c.
Proof.
  intro C;rewrite ScanUtf8ByteClass.invalid_complement,ScanUtf8ByteClass.continuation_range by exact C.
  unfold badContinuation,Scan.cont,Scan.inRange.
  destruct(Z.of_nat c<?128)eqn:A,(192<=?Z.of_nat c)eqn:B,
    (128<=?c)%nat eqn:D,(c<=?191)%nat eqn:E;try reflexivity;
    apply Z.ltb_lt in A||apply Z.ltb_ge in A;apply Z.leb_le in B||apply Z.leb_gt in B;
    apply Nat.leb_le in D||apply Nat.leb_gt in D;apply Nat.leb_le in E||apply Nat.leb_gt in E;lia.
Qed.
Lemma char2_checked a b : (194<=a<224)%nat -> (b<256)%nat ->
  (if badContinuation(Z.of_nat b)then None else Some(value2(Z.of_nat a)(Z.of_nat b)))=
  ScanUtf8Checked.assemble2 a b.
Proof.
  intros A B;rewrite bad_continuation_source by exact B;unfold ScanUtf8Checked.assemble2.
  destruct(ScanUtf8ByteClass.invalidContinuation b);[reflexivity|].
  rewrite ScanUtf8Assembly.assemble2_exact;unfold value2.
  assert(Mod:Z.of_nat a mod 32=Z.of_nat a-192).
  { apply(ScanUtf8Assembly.block_mod _ 192 32);try reflexivity;lia. }
  assert(Range:128<=(Z.of_nat a mod 32)*64+Z.of_nat b mod 64).
  { rewrite Mod;pose proof(Z.mod_pos_bound(Z.of_nat b)64 ltac:(lia));lia. }
  rewrite(proj2(Z.ltb_ge _ _)Range);reflexivity.
Qed.
Lemma char2_low a b : (192<=a<194)%nat -> ScanUtf8Checked.assemble2 a b=None.
Proof.
  intro A;unfold ScanUtf8Checked.assemble2;destruct(ScanUtf8ByteClass.invalidContinuation b);[reflexivity|].
  rewrite ScanUtf8Assembly.assemble2_exact.
  assert(Mod:Z.of_nat a mod 32=Z.of_nat a-192).
  { apply(ScanUtf8Assembly.block_mod _ 192 32);try reflexivity;lia. }
  assert(Range:(Z.of_nat a mod 32)*64+Z.of_nat b mod 64<128).
  { rewrite Mod;pose proof(Z.mod_pos_bound(Z.of_nat b)64 ltac:(lia));lia. }
  rewrite(proj2(Z.ltb_lt _ _)Range);reflexivity.
Qed.
Lemma char3_checked a b c : (b<256)%nat -> (c<256)%nat ->
  (if badContinuation(Z.of_nat b)||badContinuation(Z.of_nat c)then None else
    let v:=value3(Z.of_nat a)(Z.of_nat b)(Z.of_nat c)in
    if(v<?2048)||((55296<=?v)&&(v<?57344))then None else Some v)=
  ScanUtf8Checked.assemble3 a b c.
Proof.
  intros B C;rewrite !bad_continuation_source by assumption;unfold ScanUtf8Checked.assemble3.
  destruct(ScanUtf8ByteClass.invalidContinuation b||ScanUtf8ByteClass.invalidContinuation c);[reflexivity|].
  rewrite ScanUtf8Assembly.assemble3_exact;unfold value3.
  set(v:=(Z.of_nat a mod 16)*4096+(Z.of_nat b mod 64)*64+Z.of_nat c mod 64).
  assert(High:(v<?57344)=(v<=?57343)).
  { destruct(v<?57344)eqn:L,(v<=?57343)eqn:R;try reflexivity;
      apply Z.ltb_lt in L||apply Z.ltb_ge in L;apply Z.leb_le in R||apply Z.leb_gt in R;lia. }
  rewrite High;destruct(v<?2048),((55296<=?v)&&(v<=?57343));reflexivity.
Qed.
Lemma char4_checked a b c d : (b<256)%nat -> (c<256)%nat -> (d<256)%nat ->
  (if badContinuation(Z.of_nat b)||(badContinuation(Z.of_nat c)||badContinuation(Z.of_nat d))then None else
    let v:=value4(Z.of_nat a)(Z.of_nat b)(Z.of_nat c)(Z.of_nat d)in
    if(v<?65536)||(1114111<?v)then None else Some v)=
  ScanUtf8Checked.assemble4 a b c d.
Proof.
  intros B C D;rewrite !bad_continuation_source by assumption;unfold ScanUtf8Checked.assemble4.
  rewrite orb_assoc;destruct(ScanUtf8ByteClass.invalidContinuation b||ScanUtf8ByteClass.invalidContinuation c||ScanUtf8ByteClass.invalidContinuation d);[reflexivity|].
  rewrite ScanUtf8Assembly.assemble4_exact;unfold value4.
  set(v:=(Z.of_nat a mod 8)*262144+(Z.of_nat b mod 64)*4096+(Z.of_nat c mod 64)*64+Z.of_nat d mod 64).
  destruct(v<?65536),(1114111<?v);reflexivity.
Qed.
Lemma char4_high a b c d : (245<=a<248)%nat -> ScanUtf8Checked.assemble4 a b c d=None.
Proof.
  intro A;unfold ScanUtf8Checked.assemble4.
  destruct(ScanUtf8ByteClass.invalidContinuation b||ScanUtf8ByteClass.invalidContinuation c||ScanUtf8ByteClass.invalidContinuation d);[reflexivity|].
  rewrite ScanUtf8Assembly.assemble4_exact.
  assert(Mod:Z.of_nat a mod 8=Z.of_nat a-240).
  { apply(ScanUtf8Assembly.block_mod _ 240 8);try reflexivity;lia. }
  assert(Range:1114111<(Z.of_nat a mod 8)*262144+(Z.of_nat b mod 64)*4096+(Z.of_nat c mod 64)*64+Z.of_nat d mod 64).
  { rewrite Mod;pose proof(Z.mod_pos_bound(Z.of_nat b)64 ltac:(lia));pose proof(Z.mod_pos_bound(Z.of_nat c)64 ltac:(lia));pose proof(Z.mod_pos_bound(Z.of_nat d)64 ltac:(lia));lia. }
  assert(Low:((Z.of_nat a mod 8)*262144+(Z.of_nat b mod 64)*4096+(Z.of_nat c mod 64)*64+Z.of_nat d mod 64<?65536)=false)by(apply Z.ltb_ge;lia).
  rewrite Low,(proj2(Z.ltb_lt _ _)Range);reflexivity.
Qed.
Print Assumptions char2_checked.
Print Assumptions char3_checked.
Print Assumptions char4_checked.
End AguaLFrontSourceUtf8CharChecked.
